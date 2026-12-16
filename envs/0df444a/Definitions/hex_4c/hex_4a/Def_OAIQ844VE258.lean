-- Prove2me | Definitions.hex_4c.hex_4a.Def_OAIQ844VE258
-- name    : OAIQ844VE258
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T19:33:42.534281+00:00
-- url     : https://prove2.me/theorems/4c4ae57d-e2f3-5a74-9ff6-004dd757c455
-- title:
--   Definitions bundle OAIQ844VE258 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 510 declarations of OpenAI's Lean: 231 definitions, 1 inductive type or structure and 278 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_137`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_149`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_156`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_157`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_159`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_173`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_233`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_239`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_270`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_276`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_284`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_301`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_308`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_319`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_420`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_492`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_493`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_108`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_122`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_148`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_154`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_173`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_176`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_186`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_193`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_212`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_237`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_247`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_252`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_255`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_262`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_263`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_278`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_279`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_288`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_296`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_299`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_303`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_304`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_309` and 192 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_ManySortedModel_FieldHomomorphism`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/ManySortedModel/FieldHomomorphism.lean), [`EffectiveVojta_Obstruction_FullProbeCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/FullProbeCertificate.lean), [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean), [`EffectiveVojta_Obstruction_ProbeDimensions`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeDimensions.lean), [`EffectiveVojta_Transfer_GainBound`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Transfer/GainBound.lean), [`EffectiveVojta_Transfer_GaloisAction`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Transfer/GaloisAction.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE239`, `OAIQ844VE240`, `OAIQ844VE242`, `OAIQ844VE244` and `OAIQ844VE245` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE267`, `OAIQ844VE270` and `OAIQ844VE271`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.MinimalAxioms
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
import Mathlib.Algebra.Order.Ring.StandardPart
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
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.Perfect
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
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Germ.Basic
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
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Congruence.Defs
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_9e.hex_0d.Def_OAIQ844VE239
import Definitions.hex_07.hex_f7.Def_OAIQ844VE240
import Definitions.hex_37.hex_af.Def_OAIQ844VE242
import Definitions.hex_bb.hex_12.Def_OAIQ844VE244
import Definitions.hex_af.hex_69.Def_OAIQ844VE245

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_FieldHomomorphism
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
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

@[simp] lemma pull_nsmul (n : ℕ) (a) : f.pull (n • a) = n • f.pull a :=
  f.pull_smul (n : M.R) a

variable {ι : Type*} (s : Finset ι)

lemma pull_fold_sup (a) (g : ι → M.Cost K) :
    f.pull (s.fold max a g) = s.fold max (f.pull a) (fun i => f.pull (g i)) := by
  ext; simp

variable {s}

lemma pull_sup' (hs : s.Nonempty) (g : ι → M.Cost K) :
    f.pull (s.sup' hs g) = s.sup' hs (fun i => f.pull (g i)) := by
  ext; simp

end Hom

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_FullProbeCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

theorem ec73979_1394_1_503 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.low g) ec73979_1394_1_116) (ec73979_1394_1_261 g)) (ec73979_1394_1_271 P)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.low g) ec73979_1394_1_116) (ec73979_1394_1_358 g P)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P : Nat) ↦ @ec73979_1394_1_33 (ec73979_1394_1_261 g) (ec73979_1394_1_271 P) (ec73979_1394_1_358 g P) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.low g) ec73979_1394_1_116 (ec73979_1394_1_487 g P)

theorem ec73979_1394_1_550 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_53 T) (ec73979_1394_1_166 g P)) (ec73979_1394_1_468 g P T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ @ec73979_1394_1_343 T (ec73979_1394_1_166 g P) (ec73979_1394_1_442 g P) (ec73979_1394_1_468 g P T) (ec73979_1394_1_516 T) (@ec73979_1394_1_10 (ec73979_1394_1_106 g) (ec73979_1394_1_381 g) (ec73979_1394_1_44 P) (ec73979_1394_1_329 P) (ec73979_1394_1_442 g P) (@ec73979_1394_1_10 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.low g) (ec73979_1394_1_322 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec73979_1394_1_325 g) (ec73979_1394_1_381 g) (ec73979_1394_1_511 g) (ec73979_1394_1_514 g) (@ec73979_1394_1_278 g ec73979_1394_1_115 (ec73979_1394_1_325 g) (ec73979_1394_1_381 g) ec73979_1394_1_115 (ec73979_1394_1_381 g) (ec73979_1394_1_520 g) (ec73979_1394_1_331 g) (ec73979_1394_1_391 g))) (ec73979_1394_1_517 P) (@ec73979_1394_1_365 g ec73979_1394_1_115 (ec73979_1394_1_329 P) (ec73979_1394_1_442 g P) ec73979_1394_1_115 (ec73979_1394_1_442 g P) (@ec73979_1394_1_363 g (ec73979_1394_1_271 P) ec73979_1394_1_115 (ec73979_1394_1_423 g P) ec73979_1394_1_115 (ec73979_1394_1_442 g P) (ec73979_1394_1_503 g P) (ec73979_1394_1_362 g) (ec73979_1394_1_447 g P)) (ec73979_1394_1_338 P) (ec73979_1394_1_447 g P))) (@ec73979_1394_1_305 T (ec73979_1394_1_442 g P) (ec73979_1394_1_468 g P T) ec73979_1394_1_115 (ec73979_1394_1_468 g P T) (@ec73979_1394_1_291 T (ec73979_1394_1_423 g P) ec73979_1394_1_115 (ec73979_1394_1_458 g P T) ec73979_1394_1_115 (ec73979_1394_1_468 g P T) (@ec73979_1394_1_129 (ec73979_1394_1_423 g P) (ec73979_1394_1_423 g P) (ec73979_1394_1_53 T) ec73979_1394_1_116 (@ec73979_1394_1_135 (ec73979_1394_1_358 g P) (ec73979_1394_1_358 g P) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.low g) ec73979_1394_1_116 (@ec73979_1394_1_135 (ec73979_1394_1_271 P) (ec73979_1394_1_271 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec73979_1394_1_116 (ec73979_1394_1_463 P)))) (ec73979_1394_1_289 T) (ec73979_1394_1_469 g P T)) (ec73979_1394_1_15 (ec73979_1394_1_442 g P)) (ec73979_1394_1_469 g P T))

theorem ec73979_1394_1_551 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_179 g P T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g)) (ec73979_1394_1_467 g P T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ @ec73979_1394_1_464 g P T (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) (ec73979_1394_1_323 g) (ec73979_1394_1_467 g P T) (ec73979_1394_1_545 g P T) (ec73979_1394_1_513 g) (@ec73979_1394_1_438 g P T (ec73979_1394_1_323 g) (ec73979_1394_1_467 g P T) ec73979_1394_1_115 (ec73979_1394_1_467 g P T) (@ec73979_1394_1_433 g P T (ec73979_1394_1_258 g) ec73979_1394_1_115 (ec73979_1394_1_456 g P T) ec73979_1394_1_115 (ec73979_1394_1_467 g P T) (@ec73979_1394_1_367 g P (ec73979_1394_1_258 g) (ec73979_1394_1_424 g P) (ec73979_1394_1_53 T) ec73979_1394_1_116 (@ec73979_1394_1_290 P (ec73979_1394_1_258 g) (ec73979_1394_1_359 g P) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec73979_1394_1_116 (@ec73979_1394_1_129 (ec73979_1394_1_258 g) (ec73979_1394_1_258 g) (ec73979_1394_1_44 P) ec73979_1394_1_116 (ec73979_1394_1_210 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) ec73979_1394_1_116 ec73979_1394_1_408)))) (ec73979_1394_1_434 g P T) (ec73979_1394_1_471 g P T)) (ec73979_1394_1_15 (ec73979_1394_1_323 g)) (ec73979_1394_1_471 g P T))

theorem ec73979_1394_1_555 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_476 g) (ec73979_1394_1_394 P T)) (ec73979_1394_1_493 g P T) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_159 g) (ec73979_1394_1_134 P T)) (ec73979_1394_1_493 g P T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ @ec73979_1394_1_10 (ec73979_1394_1_159 g) (ec73979_1394_1_476 g) (ec73979_1394_1_134 P T) (ec73979_1394_1_394 P T) (ec73979_1394_1_493 g P T) (@ec73979_1394_1_10 (ec73979_1394_1_101 g) (ec73979_1394_1_432 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec73979_1394_1_325 g) (ec73979_1394_1_476 g) (@ec73979_1394_1_14 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.low g) (ec73979_1394_1_322 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) (ec73979_1394_1_323 g) (ec73979_1394_1_432 g) (ec73979_1394_1_511 g) (ec73979_1394_1_513 g) (@ec73979_1394_1_133 (ec73979_1394_1_323 g) (ec73979_1394_1_323 g) (ec73979_1394_1_257 g) (ec73979_1394_1_21 (ec73979_1394_1_323 g)))) (ec73979_1394_1_514 g) (@ec73979_1394_1_278 g (ec73979_1394_1_323 g) (ec73979_1394_1_325 g) (ec73979_1394_1_381 g) (ec73979_1394_1_378 g) (ec73979_1394_1_476 g) (ec73979_1394_1_520 g) (@ec73979_1394_1_26 (ec73979_1394_1_258 g) ec73979_1394_1_115 (ec73979_1394_1_325 g) (ec73979_1394_1_378 g) ec73979_1394_1_115 (ec73979_1394_1_378 g) (@ec73979_1394_1_20 (ec73979_1394_1_258 g) (ec73979_1394_1_261 g) ec73979_1394_1_115 (ec73979_1394_1_350 g) ec73979_1394_1_115 (ec73979_1394_1_378 g) (ec73979_1394_1_385 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec73979_1394_1_116 (ec73979_1394_1_462 g)) (ec73979_1394_1_9 (ec73979_1394_1_258 g)) (ec73979_1394_1_393 g)) (ec73979_1394_1_331 g) (ec73979_1394_1_393 g)) (@ec73979_1394_1_133 (ec73979_1394_1_378 g) (ec73979_1394_1_378 g) (ec73979_1394_1_354 g) (ec73979_1394_1_21 (ec73979_1394_1_378 g))))) (@ec73979_1394_1_343 T (ec73979_1394_1_44 P) (ec73979_1394_1_329 P) (ec73979_1394_1_394 P T) (ec73979_1394_1_516 T) (ec73979_1394_1_517 P) (@ec73979_1394_1_305 T (ec73979_1394_1_329 P) (ec73979_1394_1_394 P T) ec73979_1394_1_115 (ec73979_1394_1_394 P T) (@ec73979_1394_1_291 T (ec73979_1394_1_271 P) ec73979_1394_1_115 (ec73979_1394_1_366 P T) ec73979_1394_1_115 (ec73979_1394_1_394 P T) (ec73979_1394_1_398 P (ec73979_1394_1_53 T) ec73979_1394_1_116 (ec73979_1394_1_463 P)) (ec73979_1394_1_289 T) (ec73979_1394_1_401 P T)) (ec73979_1394_1_338 P) (ec73979_1394_1_401 P T)))

theorem ec73979_1394_1_556 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat), @Eq.{1} Real (ec73979_1394_1_346 g P T) (ec73979_1394_1_479 g P T) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_468 g P T) (ec73979_1394_1_479 g P T)) (ec73979_1394_1_498 g P T) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_192 g P T) (ec73979_1394_1_346 g P T)) (ec73979_1394_1_498 g P T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ @ec73979_1394_1_14 (ec73979_1394_1_192 g P T) (ec73979_1394_1_468 g P T) (ec73979_1394_1_346 g P T) (ec73979_1394_1_479 g P T) (ec73979_1394_1_498 g P T) (ec73979_1394_1_550 g P T)

theorem ec73979_1394_1_565 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_392 g T) (ec73979_1394_1_441 g P)) (ec73979_1394_1_479 g P T) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_216 g T) (ec73979_1394_1_241 g P)) (ec73979_1394_1_479 g P T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ @ec73979_1394_1_10 (ec73979_1394_1_216 g T) (ec73979_1394_1_392 g T) (ec73979_1394_1_241 g P) (ec73979_1394_1_441 g P) (ec73979_1394_1_479 g P T) (@ec73979_1394_1_10 (ec73979_1394_1_183 g) (ec73979_1394_1_327 g) (ec73979_1394_1_53 T) (ec73979_1394_1_330 T) (ec73979_1394_1_392 g T) (@ec73979_1394_1_10 ec73979_1394_1_150 (ec73979_1394_1_125 ec73979_1394_1_111 ec73979_1394_1_115) (ec73979_1394_1_41 g) (ec73979_1394_1_326 g) (ec73979_1394_1_327 g) (@ec73979_1394_1_0 ec73979_1394_1_150 (nat_lit 4) (@ec73979_1394_1_74 ec73979_1394_1_150 (nat_lit 4) (@Eq.refl.{1} Real (@ec73979_1394_1_35 (@ec73979_1394_1_6 ec73979_1394_1_84 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 2))))))) (ec73979_1394_1_515 g) (@ec73979_1394_1_26 ec73979_1394_1_111 ec73979_1394_1_115 (ec73979_1394_1_326 g) (ec73979_1394_1_327 g) ec73979_1394_1_115 (ec73979_1394_1_327 g) (@ec73979_1394_1_20 ec73979_1394_1_111 (ec73979_1394_1_267 g) ec73979_1394_1_115 (ec73979_1394_1_266 g) ec73979_1394_1_115 (ec73979_1394_1_327 g) (@ec73979_1394_1_132 ec73979_1394_1_108 ec73979_1394_1_111 (ec73979_1394_1_41 g) ec73979_1394_1_116 ec73979_1394_1_413) (ec73979_1394_1_9 ec73979_1394_1_111) (ec73979_1394_1_336 g)) (ec73979_1394_1_335 g) (ec73979_1394_1_336 g))) (ec73979_1394_1_516 T) (@ec73979_1394_1_26 (ec73979_1394_1_266 g) ec73979_1394_1_115 (ec73979_1394_1_330 T) (ec73979_1394_1_392 g T) ec73979_1394_1_115 (ec73979_1394_1_392 g T) (@ec73979_1394_1_20 (ec73979_1394_1_266 g) (ec73979_1394_1_276 T) ec73979_1394_1_115 (ec73979_1394_1_360 g T) ec73979_1394_1_115 (ec73979_1394_1_392 g T) (@ec73979_1394_1_279 g ec73979_1394_1_108 (ec73979_1394_1_266 g) (ec73979_1394_1_53 T) ec73979_1394_1_116 (@ec73979_1394_1_131 ec73979_1394_1_108 ec73979_1394_1_111 (ec73979_1394_1_41 g) ec73979_1394_1_116 ec73979_1394_1_413)) (ec73979_1394_1_9 (ec73979_1394_1_266 g)) (ec73979_1394_1_400 g T)) (ec73979_1394_1_337 T) (ec73979_1394_1_400 g T))) (@ec73979_1394_1_10 (ec73979_1394_1_203 g) (ec73979_1394_1_380 g) (ec73979_1394_1_44 P) (ec73979_1394_1_329 P) (ec73979_1394_1_441 g P) (@ec73979_1394_1_10 (ec73979_1394_1_178 g) (ec73979_1394_1_321 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec73979_1394_1_325 g) (ec73979_1394_1_380 g) (@ec73979_1394_1_10 ec73979_1394_1_155 (ec73979_1394_1_125 ec73979_1394_1_110 ec73979_1394_1_115) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec73979_1394_1_324 g) (ec73979_1394_1_321 g) (@ec73979_1394_1_0 ec73979_1394_1_155 (nat_lit 2) (@ec73979_1394_1_74 ec73979_1394_1_155 (nat_lit 2) (@Eq.refl.{1} Real (@ec73979_1394_1_3 (@ec73979_1394_1_12 ec73979_1394_1_84 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 0))))))) (ec73979_1394_1_512 g) (@ec73979_1394_1_26 ec73979_1394_1_110 ec73979_1394_1_115 (ec73979_1394_1_324 g) (ec73979_1394_1_321 g) ec73979_1394_1_115 (ec73979_1394_1_321 g) (@ec73979_1394_1_20 ec73979_1394_1_110 (ec73979_1394_1_260 g) ec73979_1394_1_115 (ec73979_1394_1_265 g) ec73979_1394_1_115 (ec73979_1394_1_321 g) (@ec73979_1394_1_4 ec73979_1394_1_110 ec73979_1394_1_108 ec73979_1394_1_110 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_1394_1_116 ec73979_1394_1_411) (ec73979_1394_1_9 ec73979_1394_1_110) (ec73979_1394_1_332 g)) (ec73979_1394_1_333 g) (ec73979_1394_1_332 g))) (ec73979_1394_1_514 g) (@ec73979_1394_1_26 (ec73979_1394_1_265 g) ec73979_1394_1_115 (ec73979_1394_1_325 g) (ec73979_1394_1_380 g) ec73979_1394_1_115 (ec73979_1394_1_380 g) (@ec73979_1394_1_20 (ec73979_1394_1_265 g) (ec73979_1394_1_261 g) ec73979_1394_1_115 (ec73979_1394_1_351 g) ec73979_1394_1_115 (ec73979_1394_1_380 g) (ec73979_1394_1_387 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec73979_1394_1_116 (ec73979_1394_1_461 g)) (ec73979_1394_1_9 (ec73979_1394_1_265 g)) (ec73979_1394_1_390 g)) (ec73979_1394_1_331 g) (ec73979_1394_1_390 g))) (ec73979_1394_1_517 P) (@ec73979_1394_1_26 (ec73979_1394_1_351 g) ec73979_1394_1_115 (ec73979_1394_1_329 P) (ec73979_1394_1_441 g P) ec73979_1394_1_115 (ec73979_1394_1_441 g P) (@ec73979_1394_1_20 (ec73979_1394_1_351 g) (ec73979_1394_1_271 P) ec73979_1394_1_115 (ec73979_1394_1_422 g P) ec73979_1394_1_115 (ec73979_1394_1_441 g P) (@ec73979_1394_1_33 (ec73979_1394_1_265 g) (ec73979_1394_1_271 P) (ec73979_1394_1_357 g P) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec73979_1394_1_116 (ec73979_1394_1_387 g (ec73979_1394_1_44 P) ec73979_1394_1_116 (ec73979_1394_1_461 g))) (ec73979_1394_1_9 (ec73979_1394_1_351 g)) (ec73979_1394_1_446 g P)) (ec73979_1394_1_338 P) (ec73979_1394_1_446 g P)))

theorem ec73979_1394_1_585 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_216 g T) (ec73979_1394_1_241 g P)) (ec73979_1394_1_479 g P T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_565 g P T (@ec73979_1394_1_26 (ec73979_1394_1_360 g T) ec73979_1394_1_115 (ec73979_1394_1_441 g P) (ec73979_1394_1_479 g P T) ec73979_1394_1_115 (ec73979_1394_1_479 g P T) (@ec73979_1394_1_20 (ec73979_1394_1_360 g T) (ec73979_1394_1_422 g P) ec73979_1394_1_115 (ec73979_1394_1_475 g P T) ec73979_1394_1_115 (ec73979_1394_1_479 g P T) (@ec73979_1394_1_33 (ec73979_1394_1_266 g) (ec73979_1394_1_422 g P) (ec73979_1394_1_455 g P) (ec73979_1394_1_53 T) ec73979_1394_1_116 (@ec73979_1394_1_279 g (ec73979_1394_1_357 g P) (ec73979_1394_1_426 g P) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec73979_1394_1_116 (@ec73979_1394_1_279 g (ec73979_1394_1_265 g) (ec73979_1394_1_355 g) (ec73979_1394_1_44 P) ec73979_1394_1_116 (@ec73979_1394_1_131 (ec73979_1394_1_265 g) (ec73979_1394_1_259 g) (ec73979_1394_1_41 g) ec73979_1394_1_116 (@ec73979_1394_1_132 ec73979_1394_1_110 ec73979_1394_1_119 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_1394_1_116 (@Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec73979_1394_1_171 ec73979_1394_1_110) (nat_lit 8) ec73979_1394_1_93 (@ec73979_1394_1_186 ec73979_1394_1_110 (nat_lit 4) (nat_lit 2) (nat_lit 8) ec73979_1394_1_144 ec73979_1394_1_112 ec73979_1394_1_107 ec73979_1394_1_22))))))) (ec73979_1394_1_9 (ec73979_1394_1_360 g T)) (ec73979_1394_1_480 g P T)) (ec73979_1394_1_15 (ec73979_1394_1_441 g P)) (ec73979_1394_1_480 g P T))

theorem ec73979_1394_1_592 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_159 g) (ec73979_1394_1_134 P T)) (ec73979_1394_1_493 g P T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_555 g P T (@ec73979_1394_1_365 g (ec73979_1394_1_378 g) (ec73979_1394_1_394 P T) (ec73979_1394_1_468 g P T) (ec73979_1394_1_467 g P T) (ec73979_1394_1_493 g P T) (@ec73979_1394_1_363 g (ec73979_1394_1_366 P T) ec73979_1394_1_115 (ec73979_1394_1_458 g P T) ec73979_1394_1_115 (ec73979_1394_1_468 g P T) (@ec73979_1394_1_4 (ec73979_1394_1_354 g) (ec73979_1394_1_271 P) (ec73979_1394_1_423 g P) (ec73979_1394_1_53 T) ec73979_1394_1_116 (ec73979_1394_1_503 g P)) (ec73979_1394_1_362 g) (ec73979_1394_1_469 g P T)) (@ec73979_1394_1_26 (ec73979_1394_1_350 g) ec73979_1394_1_115 (ec73979_1394_1_394 P T) (ec73979_1394_1_467 g P T) ec73979_1394_1_115 (ec73979_1394_1_467 g P T) (@ec73979_1394_1_20 (ec73979_1394_1_350 g) (ec73979_1394_1_366 P T) ec73979_1394_1_115 (ec73979_1394_1_456 g P T) ec73979_1394_1_115 (ec73979_1394_1_467 g P T) (@ec73979_1394_1_4 (ec73979_1394_1_350 g) (ec73979_1394_1_271 P) (ec73979_1394_1_424 g P) (ec73979_1394_1_53 T) ec73979_1394_1_116 (@ec73979_1394_1_33 (ec73979_1394_1_258 g) (ec73979_1394_1_271 P) (ec73979_1394_1_359 g P) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec73979_1394_1_116 (ec73979_1394_1_385 g (ec73979_1394_1_44 P) ec73979_1394_1_116 (ec73979_1394_1_462 g)))) (ec73979_1394_1_9 (ec73979_1394_1_350 g)) (ec73979_1394_1_471 g P T)) (ec73979_1394_1_15 (ec73979_1394_1_394 P T)) (ec73979_1394_1_471 g P T)) (ec73979_1394_1_495 g P T (ec73979_1394_1_458 g P T) (ec73979_1394_1_470 g P T)))

theorem ec73979_1394_1_599 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat), @Eq.{1} Real (ec73979_1394_1_317 g P T) (ec73979_1394_1_479 g P T) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_493 g P T) (ec73979_1394_1_479 g P T)) (ec73979_1394_1_506 g P T) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_224 g P T) (ec73979_1394_1_317 g P T)) (ec73979_1394_1_506 g P T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ @ec73979_1394_1_14 (ec73979_1394_1_224 g P T) (ec73979_1394_1_493 g P T) (ec73979_1394_1_317 g P T) (ec73979_1394_1_479 g P T) (ec73979_1394_1_506 g P T) (ec73979_1394_1_592 g P T)

theorem ec73979_1394_1_657 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_468 g P T) (ec73979_1394_1_479 g P T)) (ec73979_1394_1_498 g P T) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_192 g P T) (ec73979_1394_1_346 g P T)) (ec73979_1394_1_498 g P T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_556 g P T (ec73979_1394_1_585 g P T)

theorem ec73979_1394_1_659 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_192 g P T) (ec73979_1394_1_346 g P T)) (ec73979_1394_1_498 g P T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_657 g P T (@ec73979_1394_1_133 (ec73979_1394_1_479 g P T) (ec73979_1394_1_479 g P T) (ec73979_1394_1_458 g P T) (ec73979_1394_1_21 (ec73979_1394_1_479 g P T)))

theorem ec73979_1394_1_661 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat), @Eq.{1} Real (ec73979_1394_1_221 g P T) (ec73979_1394_1_467 g P T) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_498 g P T) (ec73979_1394_1_467 g P T)) (ec73979_1394_1_506 g P T) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_405 g P T) (ec73979_1394_1_221 g P T)) (ec73979_1394_1_506 g P T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ @ec73979_1394_1_14 (ec73979_1394_1_405 g P T) (ec73979_1394_1_498 g P T) (ec73979_1394_1_221 g P T) (ec73979_1394_1_467 g P T) (ec73979_1394_1_506 g P T) (ec73979_1394_1_659 g P T)

theorem ec73979_1394_1_670 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_493 g P T) (ec73979_1394_1_479 g P T)) (ec73979_1394_1_506 g P T) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_224 g P T) (ec73979_1394_1_317 g P T)) (ec73979_1394_1_506 g P T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_599 g P T (ec73979_1394_1_577 g P T)

theorem ec73979_1394_1_671 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_224 g P T) (ec73979_1394_1_317 g P T)) (ec73979_1394_1_506 g P T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_670 g P T (@ec73979_1394_1_25 (ec73979_1394_1_467 g P T) (ec73979_1394_1_479 g P T) (ec73979_1394_1_497 g P T) (ec73979_1394_1_458 g P T) (@Mathlib.Tactic.Ring.Common.add_pf_add_gt.{0} Real Real.instCommSemiring (ec73979_1394_1_467 g P T) ec73979_1394_1_115 (ec73979_1394_1_467 g P T) (ec73979_1394_1_475 g P T) (ec73979_1394_1_471 g P T)))

theorem ec73979_1394_1_674 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_498 g P T) (ec73979_1394_1_467 g P T)) (ec73979_1394_1_506 g P T) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_405 g P T) (ec73979_1394_1_221 g P T)) (ec73979_1394_1_506 g P T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_661 g P T (ec73979_1394_1_551 g P T)

theorem ec73979_1394_1_678 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_405 g P T) (ec73979_1394_1_221 g P T)) (ec73979_1394_1_506 g P T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_674 g P T (@ec73979_1394_1_25 (ec73979_1394_1_479 g P T) (ec73979_1394_1_467 g P T) (ec73979_1394_1_497 g P T) (ec73979_1394_1_458 g P T) (ec73979_1394_1_495 g P T (ec73979_1394_1_475 g P T) (ec73979_1394_1_470 g P T)))

theorem ec73979_1394_1_682 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat), @Eq.{1} Real (ec73979_1394_1_402 g P T) (ec73979_1394_1_506 g P T) → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec73979_1394_1_506 g P T) (ec73979_1394_1_506 g P T)) ec73979_1394_1_115 → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec73979_1394_1_459 g P T) (ec73979_1394_1_402 g P T)) ec73979_1394_1_115 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ @Mathlib.Tactic.Ring.Common.sub_congr.{0} Real Real.commRing (ec73979_1394_1_459 g P T) (ec73979_1394_1_506 g P T) (ec73979_1394_1_402 g P T) (ec73979_1394_1_506 g P T) ec73979_1394_1_115 (ec73979_1394_1_678 g P T)

theorem ec73979_1394_1_713 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat), @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec73979_1394_1_506 g P T) (ec73979_1394_1_506 g P T)) ec73979_1394_1_115 → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec73979_1394_1_459 g P T) (ec73979_1394_1_402 g P T)) ec73979_1394_1_115 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_682 g P T (ec73979_1394_1_671 g P T)

theorem ec73979_1394_1_714 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat), @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec73979_1394_1_459 g P T) (ec73979_1394_1_402 g P T)) ec73979_1394_1_115 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_713 g P T (ec73979_1394_1_564 g P T)

theorem ec73979_1394_1_715 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat), @LE.le.{0} Real (@Preorder.toLE.{0} Real ec73979_1394_1_36) ec73979_1394_1_115 ec73979_1394_1_115 → @Eq.{1} Real ec73979_1394_1_138 ec73979_1394_1_115 → @LE.le.{0} Real (@Preorder.toLE.{0} Real ec73979_1394_1_36) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddCommGroup.toAddGroup.{0} Real Real.instAddCommGroup)))) (ec73979_1394_1_459 g P T) (ec73979_1394_1_402 g P T)) ec73979_1394_1_138 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ @Mathlib.Tactic.Ring.le_congr.{0} Real (@Preorder.toLE.{0} Real ec73979_1394_1_36) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddCommGroup.toAddGroup.{0} Real Real.instAddCommGroup)))) (ec73979_1394_1_459 g P T) (ec73979_1394_1_402 g P T)) ec73979_1394_1_115 ec73979_1394_1_115 ec73979_1394_1_138 (ec73979_1394_1_714 g P T)

theorem ec73979_1394_1_716 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat), @Eq.{1} Real ec73979_1394_1_138 ec73979_1394_1_115 → @LE.le.{0} Real (@Preorder.toLE.{0} Real ec73979_1394_1_36) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddCommGroup.toAddGroup.{0} Real Real.instAddCommGroup)))) (ec73979_1394_1_459 g P T) (ec73979_1394_1_402 g P T)) ec73979_1394_1_138 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_715 g P T (@le_refl.{0} Real ec73979_1394_1_36 ec73979_1394_1_115)

theorem ec73979_1394_1_717 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat), @LE.le.{0} Real (@Preorder.toLE.{0} Real ec73979_1394_1_36) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddCommGroup.toAddGroup.{0} Real Real.instAddCommGroup)))) (ec73979_1394_1_459 g P T) (ec73979_1394_1_402 g P T)) ec73979_1394_1_138 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_716 g P T (@Mathlib.Tactic.Ring.cast_zero.{0} Real Real.instCommSemiring ec73979_1394_1_138 (@ec73979_1394_1_74 ec73979_1394_1_138 (nat_lit 0) (@Nat.cast_zero.{0} Real ec73979_1394_1_60)))

theorem ec73979_1394_1_718 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat), @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (ec73979_1394_1_459 g P T) (ec73979_1394_1_402 g P T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ @Mathlib.Tactic.LinearCombination.le_rearrange.{0} Real Real.instAddCommGroup Real.partialOrder Real.instIsOrderedAddMonoid (ec73979_1394_1_459 g P T) (ec73979_1394_1_402 g P T) (ec73979_1394_1_717 g P T)

theorem ec73979_1394_1_735 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat), @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (ec73979_1394_1_405 g P T) (ec73979_1394_1_224 g P T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_734 g P T (ec73979_1394_1_718 g P T)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma patch_budget (P T : ℕ) :
    T * (g.low * g.K * P) + 4 * g.scale.rho * T * (2 * g.C * g.K * P) ≤
      g.rate false * g.K * (T * (P : ℝ)) := by
  exact (@Eq.mpr (ec73979_1394_1_410 g P T (ec73979_1394_1_75 (ec73979_1394_1_75 (ec73979_1394_1_19 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) (ec73979_1394_1_134 P T))) (ec73979_1394_1_410 g P T (ec73979_1394_1_224 g P T)) (@id (@Eq Prop (ec73979_1394_1_410 g P T (ec73979_1394_1_75 (ec73979_1394_1_75 (ec73979_1394_1_19 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) (ec73979_1394_1_134 P T))) (ec73979_1394_1_410 g P T (ec73979_1394_1_224 g P T))) (@ec73979_1394_1_16 (ec73979_1394_1_19 g) (ec73979_1394_1_101 g) (fun (_a : Real) ↦ ec73979_1394_1_410 g P T (ec73979_1394_1_75 (ec73979_1394_1_75 _a (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) (ec73979_1394_1_134 P T))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.rate.eq_1 g))) (ec73979_1394_1_735 g P T))

lemma patch_degree {p : ℕ} (P T : ℕ) {F U : WP g.σ g.s (ZMod p)}
    (hF : Deg (wt p) (g.low * g.K * P) F) (hU : Deg (wt p) (g.C * g.K * P) U) :
    Deg (wt p) (g.rate false * g.K * (T * (P : ℝ)))
      (patchPower T (4 * g.scale.rho * T) F (g.base p ^ P * U)) := by
  have := g.C_pos
  have := g.K_pos
  have hextra : 0 ≤ 2 * g.C * g.K * (P : ℝ) := by positivity
  refine (deg_patchPower T _ hextra hF ?_).mono (g.patch_budget P T)
  have : 0 ≤ g.low * g.K * (P : ℝ) := by have := g.low_nn; positivity
  refine (((g.deg_base p).pow P).mul hU).mono ?_
  linear_combination this

variable {ι : Type}

@[reducible] noncomputable def ec73979_3284_1_79 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73979_3284_1_74

@[reducible] noncomputable def ec73979_3284_1_80 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73979_3284_1_74

@[reducible] noncomputable def ec73979_3284_1_95 :
    Nat :=
  ec73979_3284_1_80 (nat_lit 1)

@[reducible] noncomputable def ec73979_3284_1_97 :
    Nat :=
  ec73979_3284_1_79 (nat_lit 1)

@[reducible] noncomputable def ec73979_3284_1_110 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73979_3284_1_102

@[reducible] noncomputable def ec73979_3284_1_111 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73979_3284_1_87

@[reducible] noncomputable def ec73979_3284_1_116 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73979_3284_1_102

@[reducible] noncomputable def ec73979_3284_1_119 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73979_3284_1_87

@[reducible] noncomputable def ec73979_3284_1_123 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec73979_3284_1_97

@[reducible] noncomputable def ec73979_3284_1_125 :
    Nat :=
  ec73979_3284_1_119 (nat_lit 1)

@[reducible] noncomputable def ec73979_3284_1_127 :
    Nat :=
  ec73979_3284_1_80 ec73979_3284_1_20

@[reducible] noncomputable def ec73979_3284_1_132 :
    Nat :=
  Nat.add (nat_lit 0) ec73979_3284_1_95

@[reducible] noncomputable def ec73979_3284_1_134 :
    Nat :=
  ec73979_3284_1_111 (nat_lit 1)

@[reducible] noncomputable def ec73979_3284_1_135 :
    Nat :=
  ec73979_3284_1_116 (nat_lit 1)

@[reducible] noncomputable def ec73979_3284_1_137 :
    Nat :=
  ec73979_3284_1_110 (nat_lit 1)

@[reducible] noncomputable def ec73979_3284_1_143 :
    Nat :=
  ec73979_3284_1_119 ec73979_3284_1_3

@[reducible] noncomputable def ec73979_3284_1_148 :
    Nat :=
  Nat.mul (nat_lit 3) ec73979_3284_1_135

@[reducible] noncomputable def ec73979_3284_1_153 :
    Nat :=
  ec73979_3284_1_116 ec73979_3284_1_36

@[reducible] noncomputable def ec73979_3284_1_155 :
    Nat :=
  Nat.add (nat_lit 0) ec73979_3284_1_135

@[reducible] noncomputable def ec73979_3284_1_158 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec73979_3284_1_137

@[reducible] noncomputable def ec73979_3284_1_173 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec73979_3284_1_132

theorem ec73979_3284_1_174 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_62)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_62)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec73979_3284_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_62) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_62 (@Eq.refl.{1} Bool Bool.true)).2

@[reducible] noncomputable def ec73979_3284_1_177 :
    Nat :=
  ec73979_3284_1_111 ec73979_3284_1_66

@[reducible] noncomputable def ec73979_3284_1_178 :
    Nat :=
  ec73979_3284_1_110 ec73979_3284_1_63

@[reducible] noncomputable def ec73979_3284_1_180 :
    Nat :=
  ec73979_3284_1_119 ec73979_3284_1_66

@[reducible] noncomputable def ec73979_3284_1_186 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999996)) ec73979_3284_1_155

@[reducible] noncomputable def ec73979_3284_1_211 :
    Nat :=
  Nat.add ec73979_3284_1_123 ec73979_3284_1_127

@[reducible] noncomputable def ec73979_3284_1_224 :
    Nat :=
  Nat.add ec73979_3284_1_158 ec73979_3284_1_153

@[reducible] noncomputable def ec73979_3284_1_225 :
    Nat :=
  Nat.add ec73979_3284_1_134 ec73979_3284_1_177

@[reducible] noncomputable def ec73979_3284_1_227 :
    Nat :=
  Nat.add ec73979_3284_1_180 ec73979_3284_1_134

@[reducible] noncomputable def ec73979_3284_1_229 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73979_3284_1_226

@[reducible] noncomputable def ec73979_3284_1_230 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73979_3284_1_226

@[reducible] noncomputable def ec73979_3284_1_233 :
    Nat :=
  ec73979_3284_1_229 (nat_lit 1)

@[reducible] noncomputable def ec73979_3284_1_235 :
    Nat :=
  Nat.add ec73979_3284_1_178 ec73979_3284_1_148

@[reducible] noncomputable def ec73979_3284_1_237 :
    Nat :=
  ec73979_3284_1_230 (nat_lit 1)

@[reducible] noncomputable def ec73979_3284_1_238 :
    Nat :=
  ec73979_3284_1_229 ec73979_3284_1_29

@[reducible] noncomputable def ec73979_3284_1_241 :
    Nat :=
  ec73979_3284_1_230 ec73979_3284_1_29

theorem ec73979_3284_1_244 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (ec_h1 : Fintype.{0} ι) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) {b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int}, Iff (@Membership.mem.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (Finset.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int)) (@SetLike.instMembership.{0, 0} (Finset.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (@Finset.instSetLike.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int))) (@Finset.image.{0, 0} ι (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (ec73979_3284_1_213 g) z (ec73979_3284_1_10 ι ec_h1)) b) (@Exists.{1} ι fun (a : ι) ↦ And (@Membership.mem.{0, 0} ι (Finset.{0} ι) (@SetLike.instMembership.{0, 0} (Finset.{0} ι) ι (@Finset.instSetLike.{0} ι)) (ec73979_3284_1_10 ι ec_h1) a) (@Eq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (z a) b)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (ec_h1 : Fintype.{0} ι) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ @Finset.mem_image.{0, 0} ι (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (ec73979_3284_1_213 g) z (ec73979_3284_1_10 ι ec_h1)

@[reducible] noncomputable def ec73979_3284_1_247 :
    Nat :=
  Nat.add (nat_lit 0) ec73979_3284_1_241

@[reducible] noncomputable def ec73979_3284_1_249 :
    Nat :=
  ec73979_3284_1_230 ec73979_3284_1_75

@[reducible] noncomputable def ec73979_3284_1_251 :
    Nat :=
  ec73979_3284_1_229 ec73979_3284_1_75

theorem ec73979_3284_1_252 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec73979_3284_1_209 g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec73979_3284_1_209 g) ec73979_3284_1_59)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec73979_3284_1_209 g) ec73979_3284_1_59)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec73979_3284_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73979_3284_1_209 g)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec73979_3284_1_209 g) → @LE.le.{0} Real Real.instLE (ec73979_3284_1_209 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec73979_3284_1_209 g) ec73979_3284_1_59) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec73979_3284_1_209 g) ec73979_3284_1_59 (@Eq.refl.{1} Bool Bool.true)).2

@[reducible] noncomputable def ec73979_3284_1_254 :
    Nat :=
  ec73979_3284_1_229 ec73979_3284_1_100

@[reducible] noncomputable def ec73979_3284_1_255 :
    Nat :=
  ec73979_3284_1_230 ec73979_3284_1_100

@[reducible] noncomputable def ec73979_3284_1_256 :
    Nat :=
  Nat.mul (nat_lit 10) ec73979_3284_1_251

@[reducible] noncomputable def ec73979_3284_1_260 :
    Nat :=
  ec73979_3284_1_27 ec73979_3284_1_247

@[reducible] noncomputable def ec73979_3284_1_261 :
    Nat :=
  ec73979_3284_1_230 ec73979_3284_1_139

@[reducible] noncomputable def ec73979_3284_1_263 :
    Nat :=
  ec73979_3284_1_229 ec73979_3284_1_139

@[reducible] noncomputable def ec73979_3284_1_268 :
    Nat :=
  Nat.mul (nat_lit 1) ec73979_3284_1_261

@[reducible] noncomputable def ec73979_3284_1_269 :
    Nat :=
  ec73979_3284_1_229 ec73979_3284_1_144

@[reducible] noncomputable def ec73979_3284_1_270 :
    Nat :=
  Nat.add ec73979_3284_1_143 ec73979_3284_1_225

@[reducible] noncomputable def ec73979_3284_1_271 :
    Nat :=
  Nat.mul (nat_lit 594) ec73979_3284_1_263

@[reducible] noncomputable def ec73979_3284_1_272 :
    Nat :=
  ec73979_3284_1_230 ec73979_3284_1_144

@[reducible] noncomputable def ec73979_3284_1_277 :
    Nat :=
  ec73979_3284_1_230 ec73979_3284_1_181

@[reducible] noncomputable def ec73979_3284_1_278 :
    Nat :=
  Nat.mul (nat_lit 256) ec73979_3284_1_272

@[reducible] noncomputable def ec73979_3284_1_279 :
    Nat :=
  Nat.mul (nat_lit 10) ec73979_3284_1_269

@[reducible] noncomputable def ec73979_3284_1_280 :
    Nat :=
  ec73979_3284_1_229 ec73979_3284_1_181

@[reducible] noncomputable def ec73979_3284_1_282 :
    Nat :=
  Nat.add ec73979_3284_1_224 ec73979_3284_1_186

@[reducible] noncomputable def ec73979_3284_1_287 :
    Nat :=
  ec73979_3284_1_229 ec73979_3284_1_191

@[reducible] noncomputable def ec73979_3284_1_289 :
    Nat :=
  ec73979_3284_1_230 ec73979_3284_1_191

@[reducible] noncomputable def ec73979_3284_1_294 :
    Nat :=
  ec73979_3284_1_229 ec73979_3284_1_200

@[reducible] noncomputable def ec73979_3284_1_295 :
    Nat :=
  ec73979_3284_1_230 ec73979_3284_1_200

@[reducible] noncomputable def ec73979_3284_1_296 :
    Nat :=
  Nat.mul (nat_lit 2) ec73979_3284_1_287

@[reducible] noncomputable def ec73979_3284_1_298 :
    Nat :=
  ec73979_3284_1_229 ec73979_3284_1_210

@[reducible] noncomputable def ec73979_3284_1_299 :
    Nat :=
  ec73979_3284_1_230 ec73979_3284_1_210

@[reducible] noncomputable def ec73979_3284_1_301 :
    Nat :=
  Nat.mul (nat_lit 4) ec73979_3284_1_294

@[reducible] noncomputable def ec73979_3284_1_307 :
    Nat :=
  ec73979_3284_1_229 ec73979_3284_1_216

@[reducible] noncomputable def ec73979_3284_1_309 :
    Nat :=
  ec73979_3284_1_230 ec73979_3284_1_216

theorem ec73979_3284_1_312 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000008) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000008) ec73979_3284_1_102 (ec73979_3284_1_302 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) ec73979_3284_1_102 (ec73979_3284_1_302 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73979_3284_1_102 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000008) ec73979_3284_1_102 (ec73979_3284_1_302 g)

theorem ec73979_3284_1_314 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000008) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000008) ec73979_3284_1_102 (ec73979_3284_1_302 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) ec73979_3284_1_102 (ec73979_3284_1_302 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73979_3284_1_102 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000008) ec73979_3284_1_102 (ec73979_3284_1_302 g)

theorem ec73979_3284_1_316 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000008) ec73979_3284_1_102 (ec73979_3284_1_302 g) ec73979_3284_1_102 (ec73979_3284_1_302 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000008) ec73979_3284_1_102 (ec73979_3284_1_302 g)

theorem ec73979_3284_1_317 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000008) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000008) ec73979_3284_1_102 (ec73979_3284_1_302 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000008) ec73979_3284_1_102 (ec73979_3284_1_302 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000008) ec73979_3284_1_102 (ec73979_3284_1_302 g)

theorem ec73979_3284_1_318 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_3284_1_315 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_3284_1_315 g) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_3284_1_315 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec73979_3284_1_315 g)

theorem ec73979_3284_1_319 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_3284_1_315 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_3284_1_315 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_3284_1_315 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73979_3284_1_315 g)

theorem ec73979_3284_1_329 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_320 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_22 (ec73979_3284_1_320 g)

theorem ec73979_3284_1_330 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) {b₁ b₂ c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_320 g) b₁) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_320 g) b₂) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_320 g) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) d :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec73979_3284_1_30 (ec73979_3284_1_320 g)

theorem ec73979_3284_1_333 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec73979_3284_1_74 ec73979_3284_1_311 ec73979_3284_1_74 ec73979_3284_1_311 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec73979_3284_1_74 ec73979_3284_1_311

theorem ec73979_3284_1_334 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec73979_3284_1_74 ec73979_3284_1_311 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec73979_3284_1_74 ec73979_3284_1_311) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73979_3284_1_74 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec73979_3284_1_74 ec73979_3284_1_311

theorem ec73979_3284_1_335 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec73979_3284_1_74 ec73979_3284_1_311 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec73979_3284_1_74 ec73979_3284_1_311) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73979_3284_1_74 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec73979_3284_1_74 ec73979_3284_1_311

@[reducible] noncomputable def ec73979_3284_1_340 :
    Nat :=
  Nat.add ec73979_3284_1_238 ec73979_3284_1_261

@[reducible] noncomputable def ec73979_3284_1_341 :
    Nat :=
  Nat.add ec73979_3284_1_256 ec73979_3284_1_254

@[reducible] noncomputable def ec73979_3284_1_342 :
    Nat :=
  Nat.add ec73979_3284_1_263 ec73979_3284_1_249

@[reducible] noncomputable def ec73979_3284_1_344 :
    Nat :=
  ec73979_3284_1_27 ec73979_3284_1_340

@[reducible] noncomputable def ec73979_3284_1_348 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8959)) ec73979_3284_1_342

@[reducible] noncomputable def ec73979_3284_1_352 :
    Nat :=
  Nat.add ec73979_3284_1_233 ec73979_3284_1_299

@[reducible] noncomputable def ec73979_3284_1_353 :
    Nat :=
  Nat.add ec73979_3284_1_279 ec73979_3284_1_255

theorem ec73979_3284_1_354 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) {b c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_320 g) b) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_166 b) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_320 g) ec73979_3284_1_166) b) d :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec73979_3284_1_35 (ec73979_3284_1_320 g) ec73979_3284_1_166

@[reducible] noncomputable def ec73979_3284_1_355 :
    Nat :=
  ec73979_3284_1_33 ec73979_3284_1_352

@[reducible] noncomputable def ec73979_3284_1_357 :
    Nat :=
  ec73979_3284_1_33 ec73979_3284_1_353

@[reducible] noncomputable def ec73979_3284_1_358 :
    Nat :=
  Nat.add ec73979_3284_1_271 ec73979_3284_1_278

theorem ec73979_3284_1_360 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec73979_3284_1_87 (ec73979_3284_1_347 g) ec73979_3284_1_87 (ec73979_3284_1_347 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec73979_3284_1_87 (ec73979_3284_1_347 g)

theorem ec73979_3284_1_362 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec73979_3284_1_87 (ec73979_3284_1_347 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec73979_3284_1_87 (ec73979_3284_1_347 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73979_3284_1_87 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec73979_3284_1_87 (ec73979_3284_1_347 g)

theorem ec73979_3284_1_363 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec73979_3284_1_87 (ec73979_3284_1_347 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec73979_3284_1_87 (ec73979_3284_1_347 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73979_3284_1_87 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec73979_3284_1_87 (ec73979_3284_1_347 g)

theorem ec73979_3284_1_364 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec73979_3284_1_87 (ec73979_3284_1_347 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec73979_3284_1_87 (ec73979_3284_1_347 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec73979_3284_1_87 (ec73979_3284_1_347 g)

@[reducible] noncomputable def ec73979_3284_1_366 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 34)) ec73979_3284_1_358

@[reducible] noncomputable def ec73979_3284_1_367 :
    Nat :=
  Nat.add ec73979_3284_1_295 ec73979_3284_1_268

@[reducible] noncomputable def ec73979_3284_1_368 :
    Nat :=
  Nat.add ec73979_3284_1_296 ec73979_3284_1_277

@[reducible] noncomputable def ec73979_3284_1_374 :
    Nat :=
  ec73979_3284_1_23 ec73979_3284_1_368

@[reducible] noncomputable def ec73979_3284_1_376 :
    Nat :=
  Nat.add ec73979_3284_1_301 ec73979_3284_1_289

@[reducible] noncomputable def ec73979_3284_1_377 :
    Nat :=
  Nat.add ec73979_3284_1_280 ec73979_3284_1_309

theorem ec73979_3284_1_378 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_3284_1_371 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_26 (ec73979_3284_1_371 g)

theorem ec73979_3284_1_379 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_373 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_373 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_8 (ec73979_3284_1_373 g)

theorem ec73979_3284_1_380 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_372 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_372 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_8 (ec73979_3284_1_372 g)

@[reducible] noncomputable def ec73979_3284_1_381 :
    Nat :=
  Nat.add ec73979_3284_1_298 ec73979_3284_1_295

theorem ec73979_3284_1_382 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) {b b' c : Real}, @Eq.{1} Real (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec73979_3284_1_176 (ec73979_3284_1_320 g) ec73979_3284_1_166) → @Eq.{1} Real b b' → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_176 (ec73979_3284_1_320 g) ec73979_3284_1_166) b') c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) b) c :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec73979_3284_1_1 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec73979_3284_1_176 (ec73979_3284_1_320 g) ec73979_3284_1_166)

@[reducible] noncomputable def ec73979_3284_1_383 :
    Nat :=
  ec73979_3284_1_23 ec73979_3284_1_377

@[reducible] noncomputable def ec73979_3284_1_384 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 255)) ec73979_3284_1_376

@[reducible] noncomputable def ec73979_3284_1_385 :
    Nat :=
  ec73979_3284_1_33 ec73979_3284_1_381

@[reducible] noncomputable def ec73979_3284_1_387 :
    Nat :=
  Nat.add ec73979_3284_1_341 ec73979_3284_1_237

@[reducible] noncomputable def ec73979_3284_1_389 :
    Nat :=
  ec73979_3284_1_33 ec73979_3284_1_387

@[reducible] noncomputable def ec73979_3284_1_391 :
    Nat :=
  Nat.add ec73979_3284_1_260 ec73979_3284_1_344

theorem ec73979_3284_1_393 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) {b₁ b₂ c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_392 g) b₁) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_392 g) b₂) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_392 g) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) d :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec73979_3284_1_30 (ec73979_3284_1_392 g)

theorem ec73979_3284_1_394 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_392 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_22 (ec73979_3284_1_392 g)

theorem ec73979_3284_1_396 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) {b c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_392 g) b) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_166 b) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_392 g) ec73979_3284_1_166) b) d :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec73979_3284_1_35 (ec73979_3284_1_392 g) ec73979_3284_1_166

@[reducible] noncomputable def ec73979_3284_1_398 :
    Nat :=
  Nat.add ec73979_3284_1_307 ec73979_3284_1_367

@[reducible] noncomputable def ec73979_3284_1_399 :
    Nat :=
  ec73979_3284_1_23 ec73979_3284_1_398

theorem ec73979_3284_1_400 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_397 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_397 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_8 (ec73979_3284_1_397 g)

theorem ec73979_3284_1_402 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) {b b' c : Real}, @Eq.{1} Real (ec73979_3284_1_154 g) (ec73979_3284_1_397 g) → @Eq.{1} Real b b' → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_397 g) b') c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_154 g) b) c :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec73979_3284_1_1 (ec73979_3284_1_154 g) (ec73979_3284_1_397 g)

theorem ec73979_3284_1_403 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_401 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_401 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_8 (ec73979_3284_1_401 g T)

@[reducible] noncomputable def ec73979_3284_1_407 :
    Nat :=
  Nat.add ec73979_3284_1_348 ec73979_3284_1_357

theorem ec73979_3284_1_409 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000008) ec73979_3284_1_102 (ec73979_3284_1_302 g) ec73979_3284_1_63 (ec73979_3284_1_203 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_317 g ec73979_3284_1_63 ec73979_3284_1_208 (ec73979_3284_1_203 g) (ec73979_3284_1_316 g)

@[reducible] noncomputable def ec73979_3284_1_410 :
    Nat :=
  Nat.add ec73979_3284_1_384 ec73979_3284_1_355

theorem ec73979_3284_1_411 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec73979_3284_1_74 ec73979_3284_1_311 ec73979_3284_1_20 ec73979_3284_1_147 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec73979_3284_1_74 ec73979_3284_1_311 ec73979_3284_1_20 ec73979_3284_1_274 ec73979_3284_1_147 ec73979_3284_1_333

@[reducible] noncomputable def ec73979_3284_1_412 :
    Nat :=
  Nat.add ec73979_3284_1_366 ec73979_3284_1_391

@[reducible] noncomputable def ec73979_3284_1_415 :
    Nat :=
  Nat.add ec73979_3284_1_383 ec73979_3284_1_399

theorem ec73979_3284_1_416 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec73979_3284_1_87 (ec73979_3284_1_347 g) ec73979_3284_1_66 (ec73979_3284_1_291 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_364 g ec73979_3284_1_66 ec73979_3284_1_208 (ec73979_3284_1_291 g) (ec73979_3284_1_360 g)

theorem ec73979_3284_1_417 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000008) ec73979_3284_1_102 (ec73979_3284_1_302 g) ec73979_3284_1_36 ec73979_3284_1_149 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_317 g ec73979_3284_1_36 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_149 (ec73979_3284_1_409 g)

@[reducible] noncomputable def ec73979_3284_1_419 :
    Nat :=
  Nat.add ec73979_3284_1_389 ec73979_3284_1_407

@[reducible] noncomputable def ec73979_3284_1_420 :
    Nat :=
  Nat.add ec73979_3284_1_374 ec73979_3284_1_410

theorem ec73979_3284_1_422 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) ec73979_3284_1_102 (ec73979_3284_1_302 g)) ec73979_3284_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73979_3284_1_102 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_314 g (nat_lit 1) ec73979_3284_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)) (ec73979_3284_1_417 g)

@[reducible] noncomputable def ec73979_3284_1_423 :
    Nat :=
  Nat.add ec73979_3284_1_385 ec73979_3284_1_415

theorem ec73979_3284_1_425 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec73979_3284_1_87 (ec73979_3284_1_347 g) ec73979_3284_1_3 (ec73979_3284_1_105 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_364 g ec73979_3284_1_3 (ec73979_3284_1_242 g) (ec73979_3284_1_105 g) (ec73979_3284_1_416 g)

theorem ec73979_3284_1_426 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 326064) ec73979_3284_1_226 (ec73979_3284_1_424 g) ec73979_3284_1_226 (ec73979_3284_1_424 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 326064) ec73979_3284_1_226 (ec73979_3284_1_424 g)

theorem ec73979_3284_1_427 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 326064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 326064) ec73979_3284_1_226 (ec73979_3284_1_424 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 326064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 326064) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 326064) ec73979_3284_1_226 (ec73979_3284_1_424 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73979_3284_1_226 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 326064) ec73979_3284_1_226 (ec73979_3284_1_424 g)

theorem ec73979_3284_1_428 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 326064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 326064) ec73979_3284_1_226 (ec73979_3284_1_424 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 326064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 326064) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 326064) ec73979_3284_1_226 (ec73979_3284_1_424 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 326064) ec73979_3284_1_226 (ec73979_3284_1_424 g)

theorem ec73979_3284_1_429 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 326064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 326064) ec73979_3284_1_226 (ec73979_3284_1_424 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 326064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 326064) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 326064) ec73979_3284_1_226 (ec73979_3284_1_424 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73979_3284_1_226 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 326064) ec73979_3284_1_226 (ec73979_3284_1_424 g)

theorem ec73979_3284_1_431 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_3284_1_430 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_3284_1_430 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec73979_3284_1_430 g)

theorem ec73979_3284_1_432 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_3284_1_430 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_3284_1_430 g) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_3284_1_430 g) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec73979_3284_1_430 g)

theorem ec73979_3284_1_433 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_3284_1_430 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_3284_1_430 g) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_3284_1_430 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec73979_3284_1_430 g)

theorem ec73979_3284_1_434 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_3284_1_430 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_3284_1_430 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec73979_3284_1_430 g)

theorem ec73979_3284_1_435 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_3284_1_430 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_3284_1_430 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec73979_3284_1_430 g)

theorem ec73979_3284_1_436 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_3284_1_430 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_3284_1_430 g) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_3284_1_430 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec73979_3284_1_430 g)

theorem ec73979_3284_1_437 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_3284_1_430 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_3284_1_430 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_3284_1_430 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73979_3284_1_430 g)

theorem ec73979_3284_1_438 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec73979_3284_1_87 (ec73979_3284_1_347 g)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73979_3284_1_87 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_363 g (nat_lit 1) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec73979_3284_1_425 g)

@[reducible] noncomputable def ec73979_3284_1_439 :
    Nat :=
  Nat.add ec73979_3284_1_412 ec73979_3284_1_420

@[reducible] noncomputable def ec73979_3284_1_440 :
    Nat :=
  Nat.add ec73979_3284_1_419 ec73979_3284_1_423

theorem ec73979_3284_1_442 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_320 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec73979_3284_1_41 (ec73979_3284_1_320 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165 ec73979_3284_1_182 (@Eq.mpr.{0} (ec73979_3284_1_328 g (ec73979_3284_1_320 g)) (ec73979_3284_1_328 g (ec73979_3284_1_320 g)) (@id.{0} (@Eq.{1} Prop (ec73979_3284_1_328 g (ec73979_3284_1_320 g)) (ec73979_3284_1_328 g (ec73979_3284_1_320 g))) (ec73979_3284_1_240 (fun (_a : Real) ↦ ec73979_3284_1_328 g (ec73979_3284_1_297 g _a)) ec73979_3284_1_292)) (@Eq.refl.{1} Real (ec73979_3284_1_320 g)))

theorem ec73979_3284_1_443 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec73979_3284_1_24 g) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_324 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec73979_3284_1_41 (ec73979_3284_1_324 g) (ec73979_3284_1_24 g) ec73979_3284_1_165 ec73979_3284_1_182 (@Eq.mpr.{0} (ec73979_3284_1_331 g (ec73979_3284_1_324 g)) (ec73979_3284_1_331 g (ec73979_3284_1_324 g)) (@id.{0} (@Eq.{1} Prop (ec73979_3284_1_331 g (ec73979_3284_1_324 g)) (ec73979_3284_1_331 g (ec73979_3284_1_324 g))) (ec73979_3284_1_240 (fun (_a : Real) ↦ ec73979_3284_1_331 g (ec73979_3284_1_305 g _a)) ec73979_3284_1_292)) (@Eq.refl.{1} Real (ec73979_3284_1_324 g)))

theorem ec73979_3284_1_446 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 326064) ec73979_3284_1_226 (ec73979_3284_1_424 g) ec73979_3284_1_216 (ec73979_3284_1_421 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_428 g ec73979_3284_1_216 (ec73979_3284_1_253 g) (ec73979_3284_1_421 g) (ec73979_3284_1_426 g)

theorem ec73979_3284_1_447 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73979_3284_1_274 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec73979_3284_1_74 ec73979_3284_1_311 (Nat.add ec73979_3284_1_173 ec73979_3284_1_211) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73979_3284_1_274 (nat_lit 0) (ec73979_3284_1_79 ec73979_3284_1_20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec73979_3284_1_336) (ec73979_3284_1_335 ec73979_3284_1_20 ec73979_3284_1_274 ec73979_3284_1_147 ec73979_3284_1_333) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec73979_3284_1_336 ec73979_3284_1_173 ec73979_3284_1_211 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec73979_3284_1_336 ec73979_3284_1_132 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec73979_3284_1_336 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73979_3284_1_86 (nat_lit 0) ec73979_3284_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec73979_3284_1_336) (ec73979_3284_1_334 (nat_lit 1) ec73979_3284_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec73979_3284_1_411) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec73979_3284_1_336 ec73979_3284_1_118 ec73979_3284_1_274 ec73979_3284_1_123 ec73979_3284_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec73979_3284_1_336 ec73979_3284_1_86 ec73979_3284_1_97 (nat_lit 10000000000) (ec73979_3284_1_335 (nat_lit 1) ec73979_3284_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec73979_3284_1_411)) (ec73979_3284_1_334 ec73979_3284_1_20 ec73979_3284_1_274 ec73979_3284_1_147 ec73979_3284_1_333) ec73979_3284_1_361))

theorem ec73979_3284_1_448 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 326064) ec73979_3284_1_226 (ec73979_3284_1_424 g) ec73979_3284_1_210 (ec73979_3284_1_414 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_428 g ec73979_3284_1_210 ec73979_3284_1_283 (ec73979_3284_1_414 g) (ec73979_3284_1_446 g)

theorem ec73979_3284_1_449 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 326064) ec73979_3284_1_226 (ec73979_3284_1_424 g) ec73979_3284_1_200 (ec73979_3284_1_413 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_428 g ec73979_3284_1_200 (ec73979_3284_1_48 g) (ec73979_3284_1_413 g) (ec73979_3284_1_448 g)

theorem ec73979_3284_1_450 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 326064) ec73979_3284_1_226 (ec73979_3284_1_424 g)) (ec73979_3284_1_48 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73979_3284_1_226 ec73979_3284_1_200) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_429 g ec73979_3284_1_200 (ec73979_3284_1_48 g) (ec73979_3284_1_413 g) (ec73979_3284_1_448 g)

theorem ec73979_3284_1_451 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 326064) ec73979_3284_1_226 (ec73979_3284_1_424 g) ec73979_3284_1_191 (ec73979_3284_1_408 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_428 g ec73979_3284_1_191 (ec73979_3284_1_218 g) (ec73979_3284_1_408 g) (ec73979_3284_1_449 g)

theorem ec73979_3284_1_452 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 326064) ec73979_3284_1_226 (ec73979_3284_1_424 g) ec73979_3284_1_181 ec73979_3284_1_390 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_428 g ec73979_3284_1_181 (ec73979_3284_1_284 g) ec73979_3284_1_390 (ec73979_3284_1_451 g)

theorem ec73979_3284_1_453 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) (ec73979_3284_1_397 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec73979_3284_1_382 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec73979_3284_1_370 g) (ec73979_3284_1_397 g) (ec73979_3284_1_442 g) (@ec73979_3284_1_41 (ec73979_3284_1_322 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec73979_3284_1_165 ec73979_3284_1_182 (@Eq.mpr.{0} (ec73979_3284_1_326 g (ec73979_3284_1_322 g)) (ec73979_3284_1_326 g (ec73979_3284_1_322 g)) (@id.{0} (@Eq.{1} Prop (ec73979_3284_1_326 g (ec73979_3284_1_322 g)) (ec73979_3284_1_326 g (ec73979_3284_1_322 g))) (ec73979_3284_1_240 (fun (_a : Real) ↦ ec73979_3284_1_326 g (ec73979_3284_1_300 g _a)) ec73979_3284_1_292)) (@Eq.refl.{1} Real (ec73979_3284_1_322 g)))) (@ec73979_3284_1_354 g (ec73979_3284_1_370 g) (ec73979_3284_1_397 g) ec73979_3284_1_166 (ec73979_3284_1_397 g) (@ec73979_3284_1_330 g (ec73979_3284_1_322 g) ec73979_3284_1_166 (ec73979_3284_1_392 g) ec73979_3284_1_166 (ec73979_3284_1_397 g) (@ec73979_3284_1_188 (ec73979_3284_1_322 g) (ec73979_3284_1_322 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165 (ec73979_3284_1_290 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec73979_3284_1_165 ec73979_3284_1_404)) (ec73979_3284_1_329 g) (ec73979_3284_1_400 g)) (ec73979_3284_1_26 (ec73979_3284_1_370 g)) (ec73979_3284_1_400 g))

theorem ec73979_3284_1_454 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 326064) ec73979_3284_1_226 (ec73979_3284_1_424 g) ec73979_3284_1_144 ec73979_3284_1_365 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_428 g ec73979_3284_1_144 ec73979_3284_1_44 ec73979_3284_1_365 (ec73979_3284_1_452 g)

theorem ec73979_3284_1_455 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 326064) ec73979_3284_1_226 (ec73979_3284_1_424 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73979_3284_1_221) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73979_3284_1_226 ec73979_3284_1_139) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_427 g ec73979_3284_1_139 ec73979_3284_1_221 ec73979_3284_1_304 (ec73979_3284_1_454 g)

theorem ec73979_3284_1_456 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 326064) ec73979_3284_1_226 (ec73979_3284_1_424 g) ec73979_3284_1_139 ec73979_3284_1_304 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_428 g ec73979_3284_1_139 ec73979_3284_1_221 ec73979_3284_1_304 (ec73979_3284_1_454 g)

theorem ec73979_3284_1_457 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 326064) ec73979_3284_1_226 (ec73979_3284_1_424 g)) ec73979_3284_1_221 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73979_3284_1_226 ec73979_3284_1_139) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_429 g ec73979_3284_1_139 ec73979_3284_1_221 ec73979_3284_1_304 (ec73979_3284_1_454 g)

theorem ec73979_3284_1_458 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 326064) ec73979_3284_1_226 (ec73979_3284_1_424 g) ec73979_3284_1_100 ec73979_3284_1_258 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_428 g ec73979_3284_1_100 ec73979_3284_1_53 ec73979_3284_1_258 (ec73979_3284_1_456 g)

theorem ec73979_3284_1_459 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 326064) ec73979_3284_1_226 (ec73979_3284_1_424 g) ec73979_3284_1_75 ec73979_3284_1_215 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_428 g ec73979_3284_1_75 ec73979_3284_1_46 ec73979_3284_1_215 (ec73979_3284_1_458 g)

theorem ec73979_3284_1_460 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 326064) ec73979_3284_1_226 (ec73979_3284_1_424 g) ec73979_3284_1_29 ec73979_3284_1_138 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_428 g ec73979_3284_1_29 ec73979_3284_1_86 ec73979_3284_1_138 (ec73979_3284_1_459 g)

theorem ec73979_3284_1_461 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_3284_1_430 g) (Nat.mul (Nat.succ (nat_lit 29621)) ec73979_3284_1_340) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_434 g ec73979_3284_1_340 Bool.false (nat_lit 29621) (ec73979_3284_1_436 g ec73979_3284_1_86 ec73979_3284_1_221 ec73979_3284_1_238 ec73979_3284_1_261 (ec73979_3284_1_427 g ec73979_3284_1_29 ec73979_3284_1_86 ec73979_3284_1_138 (ec73979_3284_1_459 g)) (ec73979_3284_1_457 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec73979_3284_1_221 ec73979_3284_1_86 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo))

theorem ec73979_3284_1_462 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_3284_1_430 g) ec73979_3284_1_357 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_3284_1_430 g) (Nat.add ec73979_3284_1_348 ec73979_3284_1_357) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_437 g ec73979_3284_1_348 ec73979_3284_1_357 Bool.false Bool.false (ec73979_3284_1_434 g ec73979_3284_1_342 Bool.false (nat_lit 8959) (ec73979_3284_1_436 g ec73979_3284_1_221 ec73979_3284_1_46 ec73979_3284_1_263 ec73979_3284_1_249 (ec73979_3284_1_455 g) (ec73979_3284_1_429 g ec73979_3284_1_75 ec73979_3284_1_46 ec73979_3284_1_215 (ec73979_3284_1_458 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)))

theorem ec73979_3284_1_463 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_3284_1_430 g) ec73979_3284_1_54 ec73979_3284_1_237 → @Eq.{1} Real ec73979_3284_1_54 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73979_3284_1_83 ec73979_3284_1_53) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_3284_1_430 g) (Nat.add ec73979_3284_1_341 ec73979_3284_1_237) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_436 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73979_3284_1_83 ec73979_3284_1_53) ec73979_3284_1_54 ec73979_3284_1_341 ec73979_3284_1_237 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec73979_3284_1_430 g) ec73979_3284_1_83 ec73979_3284_1_53 ec73979_3284_1_256 ec73979_3284_1_254 (ec73979_3284_1_435 g ec73979_3284_1_46 ec73979_3284_1_251 (nat_lit 10) (ec73979_3284_1_427 g ec73979_3284_1_75 ec73979_3284_1_46 ec73979_3284_1_215 (ec73979_3284_1_458 g))) (ec73979_3284_1_427 g ec73979_3284_1_100 ec73979_3284_1_53 ec73979_3284_1_258 (ec73979_3284_1_456 g)))

theorem ec73979_3284_1_464 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_3284_1_430 g) (Nat.add ec73979_3284_1_384 ec73979_3284_1_355) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_437 g ec73979_3284_1_384 ec73979_3284_1_355 Bool.false Bool.false (ec73979_3284_1_434 g ec73979_3284_1_376 Bool.false (nat_lit 255) (ec73979_3284_1_436 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec73979_3284_1_48 g)) (ec73979_3284_1_218 g) ec73979_3284_1_301 ec73979_3284_1_289 (ec73979_3284_1_435 g (ec73979_3284_1_48 g) ec73979_3284_1_294 (nat_lit 4) (ec73979_3284_1_427 g ec73979_3284_1_200 (ec73979_3284_1_48 g) (ec73979_3284_1_413 g) (ec73979_3284_1_448 g))) (ec73979_3284_1_429 g ec73979_3284_1_191 (ec73979_3284_1_218 g) (ec73979_3284_1_408 g) (ec73979_3284_1_449 g)) (ec73979_3284_1_174 g).2.1)) (ec73979_3284_1_434 g ec73979_3284_1_352 Bool.false (nat_lit 895) (ec73979_3284_1_436 g ec73979_3284_1_54 ec73979_3284_1_283 ec73979_3284_1_233 ec73979_3284_1_299 (ec73979_3284_1_427 g (nat_lit 1) ec73979_3284_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 326064)) (ec73979_3284_1_460 g)) (ec73979_3284_1_429 g ec73979_3284_1_210 ec73979_3284_1_283 (ec73979_3284_1_414 g) (ec73979_3284_1_446 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec73979_3284_1_274 Bool.false (nat_lit 10000000000) (nat_lit 1) ec73979_3284_1_248)))

theorem ec73979_3284_1_465 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real ec73979_3284_1_54 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73979_3284_1_83 ec73979_3284_1_53) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_3284_1_430 g) (Nat.add ec73979_3284_1_341 ec73979_3284_1_237) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_463 g (ec73979_3284_1_429 g (nat_lit 1) ec73979_3284_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 326064)) (ec73979_3284_1_460 g))

theorem ec73979_3284_1_466 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_3284_1_430 g) (Nat.add ec73979_3284_1_341 ec73979_3284_1_237) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_465 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

theorem ec73979_3284_1_467 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_3284_1_430 g) (Nat.mul (Nat.succ (nat_lit 895)) ec73979_3284_1_387) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_434 g ec73979_3284_1_387 Bool.false (nat_lit 895) (ec73979_3284_1_466 g)

theorem ec73979_3284_1_468 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_3284_1_430 g) (Nat.add ec73979_3284_1_260 ec73979_3284_1_344) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_437 g ec73979_3284_1_260 ec73979_3284_1_344 Bool.true Bool.false (ec73979_3284_1_434 g ec73979_3284_1_247 Bool.true (nat_lit 29621) (ec73979_3284_1_432 g OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73979_3284_1_86 (nat_lit 0) ec73979_3284_1_241 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec73979_3284_1_430 g)) (ec73979_3284_1_429 g ec73979_3284_1_29 ec73979_3284_1_86 ec73979_3284_1_138 (ec73979_3284_1_459 g)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec73979_3284_1_461 g)

theorem ec73979_3284_1_469 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_3284_1_430 g) ec73979_3284_1_407 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_3284_1_430 g) (Nat.add ec73979_3284_1_389 ec73979_3284_1_407) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_437 g ec73979_3284_1_389 ec73979_3284_1_407 Bool.false Bool.false (ec73979_3284_1_467 g)

theorem ec73979_3284_1_470 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_3284_1_430 g) (Nat.add ec73979_3284_1_348 ec73979_3284_1_357) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_462 g (ec73979_3284_1_434 g ec73979_3284_1_353 Bool.false (nat_lit 895) (ec73979_3284_1_436 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec73979_3284_1_44) ec73979_3284_1_53 ec73979_3284_1_279 ec73979_3284_1_255 (ec73979_3284_1_435 g ec73979_3284_1_44 ec73979_3284_1_269 (nat_lit 10) (ec73979_3284_1_427 g ec73979_3284_1_144 ec73979_3284_1_44 ec73979_3284_1_365 (ec73979_3284_1_452 g))) (ec73979_3284_1_429 g ec73979_3284_1_100 ec73979_3284_1_53 ec73979_3284_1_258 (ec73979_3284_1_456 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 9765625) (nat_lit 10) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true))))

theorem ec73979_3284_1_471 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_3284_1_430 g) (Nat.add ec73979_3284_1_374 ec73979_3284_1_410) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_437 g ec73979_3284_1_374 ec73979_3284_1_410 Bool.false Bool.false (ec73979_3284_1_434 g ec73979_3284_1_368 Bool.false (nat_lit 127) (ec73979_3284_1_436 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec73979_3284_1_218 g)) (ec73979_3284_1_284 g) ec73979_3284_1_296 ec73979_3284_1_277 (ec73979_3284_1_435 g (ec73979_3284_1_218 g) ec73979_3284_1_287 (nat_lit 2) (ec73979_3284_1_427 g ec73979_3284_1_191 (ec73979_3284_1_218 g) (ec73979_3284_1_408 g) (ec73979_3284_1_449 g))) (ec73979_3284_1_429 g ec73979_3284_1_181 (ec73979_3284_1_284 g) ec73979_3284_1_390 (ec73979_3284_1_451 g)) (ec73979_3284_1_252 g).2.1)) (ec73979_3284_1_464 g)

theorem ec73979_3284_1_472 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_3284_1_430 g) (Nat.add ec73979_3284_1_366 ec73979_3284_1_391) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_437 g ec73979_3284_1_366 ec73979_3284_1_391 Bool.false Bool.true (ec73979_3284_1_434 g ec73979_3284_1_358 Bool.false (nat_lit 34) (ec73979_3284_1_433 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec73979_3284_1_221) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec73979_3284_1_44) ec73979_3284_1_271 ec73979_3284_1_278 (ec73979_3284_1_435 g ec73979_3284_1_221 ec73979_3284_1_263 (nat_lit 594) (ec73979_3284_1_455 g)) (ec73979_3284_1_431 g ec73979_3284_1_44 ec73979_3284_1_272 (nat_lit 256) (ec73979_3284_1_429 g ec73979_3284_1_144 ec73979_3284_1_44 ec73979_3284_1_365 (ec73979_3284_1_452 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1)) (ec73979_3284_1_468 g)

theorem ec73979_3284_1_473 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_3284_1_430 g) ec73979_3284_1_420 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_3284_1_430 g) (Nat.add ec73979_3284_1_412 ec73979_3284_1_420) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_437 g ec73979_3284_1_412 ec73979_3284_1_420 Bool.true Bool.false (ec73979_3284_1_472 g)

theorem ec73979_3284_1_474 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_3284_1_430 g) (Nat.add ec73979_3284_1_389 ec73979_3284_1_407) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_469 g (ec73979_3284_1_470 g)

theorem ec73979_3284_1_475 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_3284_1_430 g) ec73979_3284_1_423 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_3284_1_430 g) (Nat.add ec73979_3284_1_419 ec73979_3284_1_423) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_437 g ec73979_3284_1_419 ec73979_3284_1_423 Bool.false Bool.true (ec73979_3284_1_474 g)

theorem ec73979_3284_1_476 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_3284_1_430 g) (Nat.add ec73979_3284_1_412 ec73979_3284_1_420) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_473 g (ec73979_3284_1_471 g)

theorem ec73979_3284_1_477 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_3284_1_430 g) ec73979_3284_1_440 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_3284_1_430 g) (Nat.add ec73979_3284_1_439 ec73979_3284_1_440) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_437 g ec73979_3284_1_439 ec73979_3284_1_440 Bool.true Bool.true (ec73979_3284_1_476 g)

theorem ec73979_3284_1_478 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), Not (ec73979_3284_1_257 g (ec73979_3284_1_275 g)) → @LT.lt.{0} Real Real.instLT (ec73979_3284_1_275 g) (ec73979_3284_1_242 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (h : Not (ec73979_3284_1_257 g (ec73979_3284_1_275 g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec73979_3284_1_242 g) (ec73979_3284_1_275 g) h

theorem ec73979_3284_1_479 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), Not (ec73979_3284_1_257 g (ec73979_3284_1_275 g)) → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (h : Not (ec73979_3284_1_257 g (ec73979_3284_1_275 g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 326064) ec73979_3284_1_226 (ec73979_3284_1_424 g) (Nat.add ec73979_3284_1_439 ec73979_3284_1_440) (ec73979_3284_1_477 g (ec73979_3284_1_475 g (ec73979_3284_1_437 g ec73979_3284_1_385 ec73979_3284_1_415 Bool.false Bool.true (ec73979_3284_1_434 g ec73979_3284_1_381 Bool.false (nat_lit 895) (ec73979_3284_1_433 g ec73979_3284_1_283 (ec73979_3284_1_48 g) ec73979_3284_1_298 ec73979_3284_1_295 (ec73979_3284_1_427 g ec73979_3284_1_210 ec73979_3284_1_283 (ec73979_3284_1_414 g) (ec73979_3284_1_446 g)) (ec73979_3284_1_450 g) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec73979_3284_1_274 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.hC g) ec73979_3284_1_447))) (ec73979_3284_1_437 g ec73979_3284_1_383 ec73979_3284_1_399 Bool.true Bool.false (ec73979_3284_1_434 g ec73979_3284_1_377 Bool.true (nat_lit 127) (ec73979_3284_1_432 g (ec73979_3284_1_284 g) (ec73979_3284_1_253 g) ec73979_3284_1_280 ec73979_3284_1_309 (ec73979_3284_1_427 g ec73979_3284_1_181 (ec73979_3284_1_284 g) ec73979_3284_1_390 (ec73979_3284_1_451 g)) (ec73979_3284_1_429 g ec73979_3284_1_216 (ec73979_3284_1_253 g) (ec73979_3284_1_421 g) (ec73979_3284_1_426 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec73979_3284_1_275 g) (ec73979_3284_1_242 g) (ec73979_3284_1_478 g h) ((ec73979_3284_1_252 g).1 ((ec73979_3284_1_174 g).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73979_3284_1_274 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_447 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.hC g))))))) (ec73979_3284_1_434 g ec73979_3284_1_398 Bool.false (nat_lit 127) (ec73979_3284_1_433 g (ec73979_3284_1_253 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73979_3284_1_48 g) ec73979_3284_1_228) ec73979_3284_1_307 ec73979_3284_1_367 (ec73979_3284_1_427 g ec73979_3284_1_216 (ec73979_3284_1_253 g) (ec73979_3284_1_421 g) (ec73979_3284_1_426 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec73979_3284_1_430 g) (ec73979_3284_1_48 g) ec73979_3284_1_228 ec73979_3284_1_295 ec73979_3284_1_268 (ec73979_3284_1_450 g) (ec73979_3284_1_431 g ec73979_3284_1_221 ec73979_3284_1_261 (nat_lit 1) (ec73979_3284_1_457 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec73979_3284_1_242 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73979_3284_1_275 g) (ec73979_3284_1_242 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec73979_3284_1_209 g) ec73979_3284_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 1))).1 (ec73979_3284_1_478 g h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec73979_3284_1_87 (ec73979_3284_1_347 g) (Nat.add ec73979_3284_1_270 ec73979_3284_1_227) (ec73979_3284_1_242 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) (ec73979_3284_1_111 ec73979_3284_1_3) (Nat.mul (nat_lit 2) ec73979_3284_1_125) (ec73979_3284_1_363 g ec73979_3284_1_3 (ec73979_3284_1_242 g) (ec73979_3284_1_105 g) (ec73979_3284_1_416 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec73979_3284_1_359 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_125 (nat_lit 2) (ec73979_3284_1_362 g (nat_lit 1) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec73979_3284_1_425 g))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73979_3284_1_359 g) ec73979_3284_1_270 ec73979_3284_1_227 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec73979_3284_1_359 g) (ec73979_3284_1_242 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_208) ec73979_3284_1_143 ec73979_3284_1_225 (ec73979_3284_1_362 g ec73979_3284_1_3 (ec73979_3284_1_242 g) (ec73979_3284_1_105 g) (ec73979_3284_1_416 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec73979_3284_1_359 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_208 ec73979_3284_1_134 ec73979_3284_1_177 (ec73979_3284_1_438 g) (ec73979_3284_1_363 g ec73979_3284_1_66 ec73979_3284_1_208 (ec73979_3284_1_291 g) (ec73979_3284_1_360 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_208)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec73979_3284_1_359 g) ec73979_3284_1_208 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_180 ec73979_3284_1_134 (ec73979_3284_1_362 g ec73979_3284_1_66 ec73979_3284_1_208 (ec73979_3284_1_291 g) (ec73979_3284_1_360 g)) (ec73979_3284_1_438 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 40000000008) ec73979_3284_1_102 (ec73979_3284_1_302 g) (Nat.add ec73979_3284_1_235 ec73979_3284_1_282) ec73979_3284_1_208 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec73979_3284_1_116 ec73979_3284_1_63) (ec73979_3284_1_110 ec73979_3284_1_36) (ec73979_3284_1_314 g ec73979_3284_1_63 ec73979_3284_1_208 (ec73979_3284_1_203 g) (ec73979_3284_1_316 g)) (ec73979_3284_1_312 g ec73979_3284_1_36 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_149 (ec73979_3284_1_409 g)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec73979_3284_1_319 g ec73979_3284_1_235 ec73979_3284_1_282 Bool.false Bool.true (ec73979_3284_1_318 g ec73979_3284_1_208 ec73979_3284_1_109 ec73979_3284_1_178 ec73979_3284_1_148 (ec73979_3284_1_312 g ec73979_3284_1_63 ec73979_3284_1_208 (ec73979_3284_1_203 g) (ec73979_3284_1_316 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec73979_3284_1_315 g) ec73979_3284_1_86 ec73979_3284_1_135 (nat_lit 3) (ec73979_3284_1_422 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec73979_3284_1_208 ec73979_3284_1_109 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec73979_3284_1_208 ec73979_3284_1_86 Bool.false (nat_lit 3) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 3))))) (ec73979_3284_1_319 g ec73979_3284_1_224 ec73979_3284_1_186 Bool.false Bool.true (ec73979_3284_1_318 g ec73979_3284_1_118 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_158 ec73979_3284_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec73979_3284_1_315 g) ec73979_3284_1_86 ec73979_3284_1_137 (nat_lit 10000000000) (ec73979_3284_1_312 g (nat_lit 1) ec73979_3284_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)) (ec73979_3284_1_417 g))) (ec73979_3284_1_314 g ec73979_3284_1_36 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_149 (ec73979_3284_1_409 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec73979_3284_1_118 ec73979_3284_1_274 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec73979_3284_1_274 ec73979_3284_1_118 ec73979_3284_1_361) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.hC g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec73979_3284_1_315 g) ec73979_3284_1_155 Bool.true (nat_lit 9999999996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec73979_3284_1_315 g) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73979_3284_1_86 (nat_lit 0) ec73979_3284_1_135 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec73979_3284_1_315 g)) (ec73979_3284_1_422 g) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))))))))))) (@Eq.refl.{1} Bool Bool.true)

theorem ec73979_3284_1_480 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), ec73979_3284_1_257 g (ec73979_3284_1_275 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Classical.byContradiction (ec73979_3284_1_257 g (ec73979_3284_1_275 g)) (ec73979_3284_1_479 g)

theorem ec73979_3284_1_481 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), ec73979_3284_1_257 g (ec73979_3284_1_162 (ec73979_3284_1_38 g) ec73979_3284_1_59) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Eq.mpr.{0} (ec73979_3284_1_257 g (ec73979_3284_1_162 (ec73979_3284_1_38 g) ec73979_3284_1_59)) (ec73979_3284_1_257 g (ec73979_3284_1_275 g)) (@id.{0} (@Eq.{1} Prop (ec73979_3284_1_257 g (ec73979_3284_1_162 (ec73979_3284_1_38 g) ec73979_3284_1_59)) (ec73979_3284_1_257 g (ec73979_3284_1_275 g))) (@ec73979_3284_1_7 (ec73979_3284_1_38 g) (ec73979_3284_1_209 g) (fun (_a : Real) ↦ ec73979_3284_1_257 g (ec73979_3284_1_162 _a ec73979_3284_1_59)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale_S g))) (ec73979_3284_1_480 g)

theorem ec73979_3284_1_482 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), ec73979_3284_1_257 g (ec73979_3284_1_6 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @id.{0} (ec73979_3284_1_257 g (ec73979_3284_1_6 g)) (ec73979_3284_1_481 g)

theorem ec73979_3284_1_488 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_401 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_401 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_403 g T

theorem ec73979_3284_1_534 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_167 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_3284_1_510 g p) ec73979_3284_1_165) ec73979_3284_1_167)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_3284_1_510 g p) ec73979_3284_1_165) ec73979_3284_1_167) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_290 (ec73979_3284_1_510 g p) ec73979_3284_1_165 ec73979_3284_1_404

theorem ec73979_3284_1_560 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (a : Real) {e : Nat}, @Eq.{1} Nat (@Nat.rawCast.{0} Nat Nat.instAddMonoidWithOne (nat_lit 1)) e → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a e) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 1))) (ec73979_3284_1_547 g p) → @Eq.{1} Real a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_547 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @ec73979_3284_1_41 (ec73979_3284_1_547 g p)

theorem ec73979_3284_1_561 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (a : Real) {e : Nat}, @Eq.{1} Nat (@Nat.rawCast.{0} Nat Nat.instAddMonoidWithOne (nat_lit 1)) e → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a e) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 1))) (ec73979_3284_1_551 g p) → @Eq.{1} Real a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_551 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @ec73979_3284_1_41 (ec73979_3284_1_551 g p)

theorem ec73979_3284_1_581 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_3284_1_570 g p)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_26 (ec73979_3284_1_570 g p)

theorem ec73979_3284_1_583 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_577 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_577 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_8 (ec73979_3284_1_577 g p)

theorem ec73979_3284_1_591 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_585 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_585 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_8 (ec73979_3284_1_585 g T p)

theorem ec73979_3284_1_592 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_3284_1_589 g T p)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_26 (ec73979_3284_1_589 g T p)

theorem ec73979_3284_1_593 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@GroupWithZero.toMonoidWithZero.{0} Real ec73979_3284_1_91)))))) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real ec73979_3284_1_91))) (ec73979_3284_1_510 g p) ec73979_3284_1_214) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @ec73979_3284_1_140 (ec73979_3284_1_510 g p) ec73979_3284_1_214 ec73979_3284_1_231 (ec73979_3284_1_184 (ec73979_3284_1_501 g p)) ec73979_3284_1_369

theorem ec73979_3284_1_594 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_589 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_589 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_8 (ec73979_3284_1_589 g T p)

theorem ec73979_3284_1_595 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_586 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_586 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_8 (ec73979_3284_1_586 g p)

theorem ec73979_3284_1_601 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_597 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_597 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_8 (ec73979_3284_1_597 g p)

theorem ec73979_3284_1_602 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_599 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_599 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_8 (ec73979_3284_1_599 g T p)

theorem ec73979_3284_1_605 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_598 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_598 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_8 (ec73979_3284_1_598 g T p)

theorem ec73979_3284_1_606 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_600 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_600 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_8 (ec73979_3284_1_600 g T p)

theorem ec73979_3284_1_609 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_608 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_608 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_8 (ec73979_3284_1_608 g T p)

theorem ec73979_3284_1_610 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (a₁ : Real) (a₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_167 (ec73979_3284_1_547 g p)) (ec73979_3284_1_547 g p) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) ec73979_3284_1_167) (ec73979_3284_1_547 g p)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) (ec73979_3284_1_547 g p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @ec73979_3284_1_188 (ec73979_3284_1_547 g p) (ec73979_3284_1_547 g p)

theorem ec73979_3284_1_611 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_167 (ec73979_3284_1_547 g p)) (ec73979_3284_1_547 g p) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_167 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) (ec73979_3284_1_547 g p))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) (ec73979_3284_1_547 g p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @ec73979_3284_1_194 (ec73979_3284_1_547 g p) (ec73979_3284_1_547 g p)

theorem ec73979_3284_1_616 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165) ec73979_3284_1_167) (ec73979_3284_1_547 g p)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165) (ec73979_3284_1_547 g p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_610 g p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165 (ec73979_3284_1_534 g p)

theorem ec73979_3284_1_619 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165) (ec73979_3284_1_322 g)) (ec73979_3284_1_547 g p)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165) (ec73979_3284_1_567 g p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @ec73979_3284_1_14 (ec73979_3284_1_322 g) (ec73979_3284_1_547 g p) (ec73979_3284_1_567 g p) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165 (ec73979_3284_1_610 g p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec73979_3284_1_165 (ec73979_3284_1_534 g p))

theorem ec73979_3284_1_625 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), ec73979_3284_1_579 g p (ec73979_3284_1_551 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @Eq.mpr.{0} (ec73979_3284_1_579 g p (ec73979_3284_1_551 g p)) (ec73979_3284_1_579 g p (ec73979_3284_1_551 g p)) (@id.{0} (@Eq.{1} Prop (ec73979_3284_1_579 g p (ec73979_3284_1_551 g p)) (ec73979_3284_1_579 g p (ec73979_3284_1_551 g p))) (ec73979_3284_1_240 (fun (_a : Real) ↦ ec73979_3284_1_579 g p (ec73979_3284_1_535 g p _a)) ec73979_3284_1_292)) (@Eq.refl.{1} Real (ec73979_3284_1_551 g p))

theorem ec73979_3284_1_626 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), ec73979_3284_1_572 g p (ec73979_3284_1_547 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @Eq.mpr.{0} (ec73979_3284_1_572 g p (ec73979_3284_1_547 g p)) (ec73979_3284_1_572 g p (ec73979_3284_1_547 g p)) (@id.{0} (@Eq.{1} Prop (ec73979_3284_1_572 g p (ec73979_3284_1_547 g p)) (ec73979_3284_1_572 g p (ec73979_3284_1_547 g p))) (ec73979_3284_1_240 (fun (_a : Real) ↦ ec73979_3284_1_572 g p (ec73979_3284_1_538 g p _a)) ec73979_3284_1_292)) (@Eq.refl.{1} Real (ec73979_3284_1_547 g p))

theorem ec73979_3284_1_627 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (ec73979_3284_1_510 g p) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_547 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @ec73979_3284_1_560 g p (ec73979_3284_1_510 g p) ec73979_3284_1_165 ec73979_3284_1_182 (ec73979_3284_1_626 g p)

theorem ec73979_3284_1_631 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_160 T) (ec73979_3284_1_511 g p)) (ec73979_3284_1_589 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ @ec73979_3284_1_196 T (ec73979_3284_1_375 T) (ec73979_3284_1_511 g p) (ec73979_3284_1_570 g p) (ec73979_3284_1_589 g T p) (@ec73979_3284_1_337 T (ec73979_3284_1_160 T) ec73979_3284_1_165 ec73979_3284_1_182 (ec73979_3284_1_441 T)) (@ec73979_3284_1_560 g p (ec73979_3284_1_511 g p) ec73979_3284_1_165 ec73979_3284_1_182 (ec73979_3284_1_626 g p)) (@ec73979_3284_1_356 T (ec73979_3284_1_570 g p) (ec73979_3284_1_589 g T p) ec73979_3284_1_166 (ec73979_3284_1_589 g T p) (@ec73979_3284_1_338 T (ec73979_3284_1_547 g p) ec73979_3284_1_166 (ec73979_3284_1_568 g T p) ec73979_3284_1_166 (ec73979_3284_1_589 g T p) (ec73979_3284_1_610 g p (ec73979_3284_1_51 T) ec73979_3284_1_165 (ec73979_3284_1_534 g p)) (ec73979_3284_1_339 T) (ec73979_3284_1_594 g T p)) (ec73979_3284_1_581 g p) (ec73979_3284_1_594 g T p))

theorem ec73979_3284_1_645 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_3284_1_570 g p)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_581 g p

theorem ec73979_3284_1_646 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_597 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_597 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_601 g p

theorem ec73979_3284_1_653 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (ec73979_3284_1_510 g p) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_547 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_627 g p

theorem ec73979_3284_1_658 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_167 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_3284_1_510 g p) ec73979_3284_1_165) ec73979_3284_1_167)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_3284_1_510 g p) ec73979_3284_1_165) ec73979_3284_1_167) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_534 g p

theorem ec73979_3284_1_659 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_586 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_586 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_595 g p

theorem ec73979_3284_1_660 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_577 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_577 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_583 g p

theorem ec73979_3284_1_663 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_167 (ec73979_3284_1_547 g p)) (ec73979_3284_1_547 g p) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_167 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) (ec73979_3284_1_547 g p))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) (ec73979_3284_1_547 g p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_611 g p

theorem ec73979_3284_1_666 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165) ec73979_3284_1_167) (ec73979_3284_1_547 g p)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165) (ec73979_3284_1_547 g p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_616 g p

theorem ec73979_3284_1_670 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), ec73979_3284_1_579 g p (ec73979_3284_1_551 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_625 g p

theorem ec73979_3284_1_672 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@GroupWithZero.toMonoidWithZero.{0} Real ec73979_3284_1_91)))))) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real ec73979_3284_1_91))) (ec73979_3284_1_510 g p) ec73979_3284_1_214) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_593 g p

theorem ec73979_3284_1_674 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165) (ec73979_3284_1_322 g)) (ec73979_3284_1_547 g p)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165) (ec73979_3284_1_567 g p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_619 g p

theorem ec73979_3284_1_679 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (a : Real) {e : Nat}, @Eq.{1} Nat (@Nat.rawCast.{0} Nat Nat.instAddMonoidWithOne (nat_lit 1)) e → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a e) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 1))) (ec73979_3284_1_551 g p) → @Eq.{1} Real a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_551 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_561 g p

theorem ec73979_3284_1_680 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_401 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_401 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_488 g T

theorem ec73979_3284_1_692 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_608 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_608 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_609 g T p

theorem ec73979_3284_1_694 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_585 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_585 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_591 g T p

theorem ec73979_3284_1_699 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_598 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_598 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_605 g T p

theorem ec73979_3284_1_700 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_599 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_599 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_602 g T p

theorem ec73979_3284_1_702 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_160 T) (ec73979_3284_1_511 g p)) (ec73979_3284_1_589 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_631 g T p

theorem ec73979_3284_1_709 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_600 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_600 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_606 g T p

theorem ec73979_3284_1_712 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_3284_1_589 g T p)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_592 g T p

theorem ec73979_3284_1_725 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) {p_1 : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → Prop} (w : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)), p_1 w → @Exists.{1} (@ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) p_1 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @Exists.intro.{1} (@ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp))

theorem ec73979_3284_1_726 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) {p_1 : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → Prop} {motive : @Exists.{1} (@ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) p_1 → Prop} (t : @Exists.{1} (@ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) p_1), (∀ (w : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) (h : p_1 w), motive (@Exists.intro.{1} (@ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) p_1 w h)) → motive t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @Exists.casesOn.{1} (@ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp))

theorem ec73979_3284_1_738 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) {a₁ a₂ : @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)} (f : @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → Prop), @Eq.{1} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @congrArg.{1, 1} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) Prop

theorem ec73979_3284_1_749 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) {d e : Real} {w : Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real} {f : @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)}, @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) w d f → @LE.le.{0} Real Real.instLE d e → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) w e f :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @OAI.NumberTheory.ABC.Witt.Deg.mono.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)

theorem ec73979_3284_1_751 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) {d : Real} {w : Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real} {f : @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)}, @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) w d f → ∀ (n : Nat), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) w (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast n) d) (@HPow.hPow.{0, 0, 0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) Nat (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) (@instHPow.{0, 0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) Nat (@NPow.toPow.{0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) (@Monoid.toNPow.{0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) (@Semiring.toMonoid.{0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73979_3284_1_718 p hp)) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat Nat.instAddMonoid)))))) f n) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @OAI.NumberTheory.ABC.Witt.Deg.pow.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)

@[reducible] noncomputable def ec73979_3284_1_759 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p → Prop :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) (_a : ZMod p) ↦ ec73979_3284_1_485 p _a (ec73979_3284_1_756 p hp)

theorem ec73979_3284_1_795 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_167 (ec73979_3284_1_547 g p)) (ec73979_3284_1_547 g p) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_167 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) (ec73979_3284_1_547 g p))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) (ec73979_3284_1_547 g p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_663 g p

theorem ec73979_3284_1_798 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_167 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_3284_1_510 g p) ec73979_3284_1_165) ec73979_3284_1_167)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_3284_1_510 g p) ec73979_3284_1_165) ec73979_3284_1_167) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_658 g p

theorem ec73979_3284_1_806 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), ec73979_3284_1_579 g p (ec73979_3284_1_551 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_670 g p

theorem ec73979_3284_1_807 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_597 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_597 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_646 g p

@[reducible] noncomputable def ec73979_3284_1_811 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p → Prop :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_759 p hp

@[reducible] noncomputable def ec73979_3284_1_820 :
    (p : Nat) → Fact (Nat.Prime p) → Semiring.{0} (ZMod p) :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_720 p hp

theorem ec73979_3284_1_824 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_401 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_401 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_680 g T

theorem ec73979_3284_1_825 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_586 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_586 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_659 g p

theorem ec73979_3284_1_828 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165) (ec73979_3284_1_322 g)) (ec73979_3284_1_547 g p)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165) (ec73979_3284_1_567 g p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_674 g p

theorem ec73979_3284_1_831 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@GroupWithZero.toMonoidWithZero.{0} Real ec73979_3284_1_91)))))) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real ec73979_3284_1_91))) (ec73979_3284_1_510 g p) ec73979_3284_1_214) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_672 g p

theorem ec73979_3284_1_835 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_577 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_577 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_660 g p

theorem ec73979_3284_1_839 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (a : Real) {e : Nat}, @Eq.{1} Nat (@Nat.rawCast.{0} Nat Nat.instAddMonoidWithOne (nat_lit 1)) e → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a e) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 1))) (ec73979_3284_1_551 g p) → @Eq.{1} Real a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_551 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_679 g p

theorem ec73979_3284_1_842 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165) ec73979_3284_1_167) (ec73979_3284_1_547 g p)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165) (ec73979_3284_1_547 g p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_666 g p

theorem ec73979_3284_1_844 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (ec73979_3284_1_510 g p) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_547 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_653 g p

theorem ec73979_3284_1_849 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_3284_1_570 g p)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_645 g p

theorem ec73979_3284_1_850 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_160 T) (ec73979_3284_1_511 g p)) (ec73979_3284_1_589 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_702 g T p

theorem ec73979_3284_1_856 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) {d : Real} {w : Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real} {f : @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)}, @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) w d f → ∀ (n : Nat), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) w (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast n) d) (@HPow.hPow.{0, 0, 0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) Nat (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) (@instHPow.{0, 0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) Nat (@NPow.toPow.{0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) (@Monoid.toNPow.{0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) (@Semiring.toMonoid.{0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73979_3284_1_718 p hp)) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat Nat.instAddMonoid)))))) f n) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_751 g p hp

theorem ec73979_3284_1_863 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) {p_1 : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → Prop} (w : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)), p_1 w → @Exists.{1} (@ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) p_1 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_725 g p hp

theorem ec73979_3284_1_865 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_608 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_608 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_692 g T p

theorem ec73979_3284_1_871 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_598 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_598 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_699 g T p

theorem ec73979_3284_1_876 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_3284_1_589 g T p)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_712 g T p

theorem ec73979_3284_1_878 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) {a₁ a₂ : @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)} (f : @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → Prop), @Eq.{1} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_738 g p hp

theorem ec73979_3284_1_901 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) {d e : Real} {w : Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real} {f : @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)}, @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) w d f → @LE.le.{0} Real Real.instLE d e → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) w e f :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_749 g p hp

theorem ec73979_3284_1_902 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_600 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_600 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_709 g T p

theorem ec73979_3284_1_904 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_599 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_599 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_700 g T p

theorem ec73979_3284_1_911 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_585 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_585 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_694 g T p

theorem ec73979_3284_1_933 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_401 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_401 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_824 g T

theorem ec73979_3284_1_937 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), ec73979_3284_1_579 g p (ec73979_3284_1_551 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_806 g p

@[reducible] noncomputable def ec73979_3284_1_938 :
    (p : Nat) → Fact (Nat.Prime p) → Semiring.{0} (ZMod p) :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_820 p hp

theorem ec73979_3284_1_941 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (a : Real) {e : Nat}, @Eq.{1} Nat (@Nat.rawCast.{0} Nat Nat.instAddMonoidWithOne (nat_lit 1)) e → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a e) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 1))) (ec73979_3284_1_551 g p) → @Eq.{1} Real a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_551 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_839 g p

theorem ec73979_3284_1_948 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (ec73979_3284_1_510 g p) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_547 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_844 g p

theorem ec73979_3284_1_955 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_3284_1_570 g p)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_849 g p

theorem ec73979_3284_1_956 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_167 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_3284_1_510 g p) ec73979_3284_1_165) ec73979_3284_1_167)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_3284_1_510 g p) ec73979_3284_1_165) ec73979_3284_1_167) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_798 g p

theorem ec73979_3284_1_957 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_597 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_597 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_807 g p

theorem ec73979_3284_1_964 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_167 (ec73979_3284_1_547 g p)) (ec73979_3284_1_547 g p) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_167 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) (ec73979_3284_1_547 g p))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) (ec73979_3284_1_547 g p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_795 g p

theorem ec73979_3284_1_966 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_577 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_577 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_835 g p

theorem ec73979_3284_1_967 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165) (ec73979_3284_1_322 g)) (ec73979_3284_1_547 g p)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165) (ec73979_3284_1_567 g p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_828 g p

@[reducible] noncomputable def ec73979_3284_1_974 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_830 p hp

theorem ec73979_3284_1_976 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_586 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_586 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_825 g p

theorem ec73979_3284_1_979 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@GroupWithZero.toMonoidWithZero.{0} Real ec73979_3284_1_91)))))) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real ec73979_3284_1_91))) (ec73979_3284_1_510 g p) ec73979_3284_1_214) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_831 g p

@[reducible] noncomputable def ec73979_3284_1_980 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p → Prop :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_811 p hp

@[reducible] noncomputable def ec73979_3284_1_981 :
    (p : Nat) → Fact (Nat.Prime p) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_817 p hp

theorem ec73979_3284_1_983 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165) ec73979_3284_1_167) (ec73979_3284_1_547 g p)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165) (ec73979_3284_1_547 g p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_842 g p

theorem ec73979_3284_1_985 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_598 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_598 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_871 g T p

theorem ec73979_3284_1_989 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) {p_1 : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → Prop} (w : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)), p_1 w → @Exists.{1} (@ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) p_1 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_863 g p hp

theorem ec73979_3284_1_999 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_608 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_608 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_865 g T p

theorem ec73979_3284_1_1013 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_585 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_585 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_911 g T p

theorem ec73979_3284_1_1017 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_599 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_599 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_904 g T p

theorem ec73979_3284_1_1019 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_160 T) (ec73979_3284_1_511 g p)) (ec73979_3284_1_589 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_850 g T p

theorem ec73979_3284_1_1023 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) {a₁ a₂ : @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)} (f : @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → Prop), @Eq.{1} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_878 g p hp

theorem ec73979_3284_1_1028 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_600 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_600 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_902 g T p

theorem ec73979_3284_1_1037 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) {d e : Real} {w : Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real} {f : @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)}, @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) w d f → @LE.le.{0} Real Real.instLE d e → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) w e f :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_901 g p hp

theorem ec73979_3284_1_1039 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_3284_1_589 g T p)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_876 g T p

theorem ec73979_3284_1_1040 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) {d : Real} {w : Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real} {f : @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)}, @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) w d f → ∀ (n : Nat), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) w (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast n) d) (@HPow.hPow.{0, 0, 0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) Nat (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) (@instHPow.{0, 0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) Nat (@NPow.toPow.{0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) (@Monoid.toNPow.{0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) (@Semiring.toMonoid.{0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73979_3284_1_718 p hp)) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat Nat.instAddMonoid)))))) f n) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_856 g p hp

@[reducible] noncomputable def ec73979_3284_1_1069 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p → Prop :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_980 p hp

@[reducible] noncomputable def ec73979_3284_1_1076 :
    (p : Nat) → Fact (Nat.Prime p) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_981 p hp

@[reducible] noncomputable def ec73979_3284_1_1079 :
    (p : Nat) → Fact (Nat.Prime p) → Semiring.{0} (ZMod p) :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_938 p hp

@[reducible] noncomputable def ec73979_3284_1_1112 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_974 p hp

@[reducible] noncomputable def ec73979_3284_1_1216 :
    (p : Nat) → Fact (Nat.Prime p) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1076 p hp

@[reducible] noncomputable def ec73979_3284_1_1229 :
    (p : Nat) → Fact (Nat.Prime p) → Semiring.{0} (ZMod p) :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1079 p hp

@[reducible] noncomputable def ec73979_3284_1_1238 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p → Prop :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1069 p hp

@[reducible] noncomputable def ec73979_3284_1_1241 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1112 p hp

@[reducible] noncomputable def ec73979_3284_1_1361 :
    (p : Nat) → Fact (Nat.Prime p) → Semiring.{0} (ZMod p) :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1229 p hp

@[reducible] noncomputable def ec73979_3284_1_1362 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p → Prop :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1238 p hp

@[reducible] noncomputable def ec73979_3284_1_1370 :
    (p : Nat) → Fact (Nat.Prime p) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1216 p hp

@[reducible] noncomputable def ec73979_3284_1_1376 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1241 p hp

@[reducible] noncomputable def ec73979_3284_1_1466 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1376 p hp

@[reducible] noncomputable def ec73979_3284_1_1476 :
    (p : Nat) → Fact (Nat.Prime p) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1370 p hp

@[reducible] noncomputable def ec73979_3284_1_1481 :
    (p : Nat) → Fact (Nat.Prime p) → Semiring.{0} (ZMod p) :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1361 p hp

@[reducible] noncomputable def ec73979_3284_1_1488 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p → Prop :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1362 p hp

@[reducible] noncomputable def ec73979_3284_1_1588 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1466 p hp

@[reducible] noncomputable def ec73979_3284_1_1598 :
    (p : Nat) → Fact (Nat.Prime p) → Semiring.{0} (ZMod p) :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1481 p hp

@[reducible] noncomputable def ec73979_3284_1_1621 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p → Prop :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1488 p hp

@[reducible] noncomputable def ec73979_3284_1_1625 :
    (p : Nat) → Fact (Nat.Prime p) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1476 p hp

@[reducible] noncomputable def ec73979_3284_1_1716 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p → Prop :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1621 p hp

@[reducible] noncomputable def ec73979_3284_1_1717 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1588 p hp

@[reducible] noncomputable def ec73979_3284_1_1722 :
    (p : Nat) → Fact (Nat.Prime p) → Semiring.{0} (ZMod p) :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1598 p hp

@[reducible] noncomputable def ec73979_3284_1_1737 :
    (p : Nat) → Fact (Nat.Prime p) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1625 p hp

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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

theorem ec24948_3334_1_77 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

@[reducible] noncomputable def ec24948_3334_1_137 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_107

@[reducible] noncomputable def ec24948_3334_1_149 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_100

@[reducible] noncomputable def ec24948_3334_1_156 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_107

@[reducible] noncomputable def ec24948_3334_1_157 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_100

@[reducible] noncomputable def ec24948_3334_1_159 :
    Nat :=
  ec24948_3334_1_156 (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_173 :
    Nat :=
  ec24948_3334_1_157 (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_233 :
    Nat :=
  ec24948_3334_1_137 ec24948_3334_1_67

@[reducible] noncomputable def ec24948_3334_1_239 :
    Nat :=
  Nat.mul (nat_lit 2) ec24948_3334_1_173

@[reducible] noncomputable def ec24948_3334_1_270 :
    Nat :=
  ec24948_3334_1_149 ec24948_3334_1_25

@[reducible] noncomputable def ec24948_3334_1_276 :
    Nat :=
  ec24948_3334_1_157 ec24948_3334_1_25

@[reducible] noncomputable def ec24948_3334_1_284 :
    Nat :=
  ec24948_3334_1_156 ec24948_3334_1_67

@[reducible] noncomputable def ec24948_3334_1_301 :
    Nat :=
  Nat.add (nat_lit 0) ec24948_3334_1_284

@[reducible] noncomputable def ec24948_3334_1_308 :
    Nat :=
  Nat.mul (nat_lit 4) ec24948_3334_1_233

@[reducible] noncomputable def ec24948_3334_1_319 :
    Nat :=
  Nat.add (nat_lit 0) ec24948_3334_1_276

@[reducible] noncomputable def ec24948_3334_1_420 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3)) ec24948_3334_1_301

@[reducible] noncomputable def ec24948_3334_1_492 :
    Nat :=
  Nat.add ec24948_3334_1_270 ec24948_3334_1_239

@[reducible] noncomputable def ec24948_3334_1_493 :
    Nat :=
  Nat.add ec24948_3334_1_308 ec24948_3334_1_159

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeDimensions
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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

@[reducible] noncomputable def ec4053_1551_1_108 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_92

@[reducible] noncomputable def ec4053_1551_1_122 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_92

@[reducible] noncomputable def ec4053_1551_1_148 :
    Nat :=
  ec4053_1551_1_122 (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_154 :
    Nat :=
  ec4053_1551_1_108 (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_173 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_140

@[reducible] noncomputable def ec4053_1551_1_176 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_129

@[reducible] noncomputable def ec4053_1551_1_186 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_129

@[reducible] noncomputable def ec4053_1551_1_193 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_140

@[reducible] noncomputable def ec4053_1551_1_212 :
    Nat :=
  Nat.mul (nat_lit 70) ec4053_1551_1_154

@[reducible] noncomputable def ec4053_1551_1_237 :
    Nat :=
  ec4053_1551_1_122 ec4053_1551_1_48

@[reducible] noncomputable def ec4053_1551_1_247 :
    Nat :=
  ec4053_1551_1_176 (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_252 :
    Nat :=
  ec4053_1551_1_186 (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_255 :
    Nat :=
  ec4053_1551_1_173 (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_262 :
    Nat :=
  ec4053_1551_1_108 ec4053_1551_1_48

@[reducible] noncomputable def ec4053_1551_1_263 :
    Nat :=
  ec4053_1551_1_193 (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_278 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_211

@[reducible] noncomputable def ec4053_1551_1_279 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_211

@[reducible] noncomputable def ec4053_1551_1_288 :
    Nat :=
  Nat.mul (nat_lit 1490954233) ec4053_1551_1_247

@[reducible] noncomputable def ec4053_1551_1_296 :
    Nat :=
  ec4053_1551_1_173 ec4053_1551_1_7

@[reducible] noncomputable def ec4053_1551_1_299 :
    Nat :=
  Nat.mul (nat_lit 7) ec4053_1551_1_252

@[reducible] noncomputable def ec4053_1551_1_303 :
    Nat :=
  Nat.mul (nat_lit 100) ec4053_1551_1_237

@[reducible] noncomputable def ec4053_1551_1_304 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec4053_1551_1_255

@[reducible] noncomputable def ec4053_1551_1_309 :
    Nat :=
  ec4053_1551_1_176 ec4053_1551_1_22

@[reducible] noncomputable def ec4053_1551_1_310 :
    Nat :=
  Nat.mul (nat_lit 146625) ec4053_1551_1_263

@[reducible] noncomputable def ec4053_1551_1_332 :
    Nat :=
  ec4053_1551_1_278 (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_333 :
    Nat :=
  ec4053_1551_1_279 (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_340 :
    Nat :=
  ec4053_1551_1_193 ec4053_1551_1_7

@[reducible] noncomputable def ec4053_1551_1_345 :
    Nat :=
  Nat.add (nat_lit 0) ec4053_1551_1_252

@[reducible] noncomputable def ec4053_1551_1_362 :
    Nat :=
  Nat.mul (nat_lit 7) ec4053_1551_1_333

@[reducible] noncomputable def ec4053_1551_1_364 :
    Nat :=
  ec4053_1551_1_173 ec4053_1551_1_69

@[reducible] noncomputable def ec4053_1551_1_365 :
    Nat :=
  ec4053_1551_1_278 ec4053_1551_1_0

@[reducible] noncomputable def ec4053_1551_1_366 :
    Nat :=
  Nat.mul (nat_lit 149095424) ec4053_1551_1_332

@[reducible] noncomputable def ec4053_1551_1_378 :
    Nat :=
  Nat.mul (nat_lit 64) ec4053_1551_1_296

@[reducible] noncomputable def ec4053_1551_1_381 :
    Nat :=
  Nat.mul (nat_lit 65536) ec4053_1551_1_340

@[reducible] noncomputable def ec4053_1551_1_382 :
    Nat :=
  Nat.mul (nat_lit 10) ec4053_1551_1_309

@[reducible] noncomputable def ec4053_1551_1_395 :
    Nat :=
  ec4053_1551_1_279 ec4053_1551_1_0

@[reducible] noncomputable def ec4053_1551_1_400 :
    Nat :=
  ec4053_1551_1_186 ec4053_1551_1_90

@[reducible] noncomputable def ec4053_1551_1_403 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 14909542259)) ec4053_1551_1_345

@[reducible] noncomputable def ec4053_1551_1_410 :
    Nat :=
  Nat.mul (nat_lit 10) ec4053_1551_1_400

@[reducible] noncomputable def ec4053_1551_1_416 :
    Nat :=
  ec4053_1551_1_279 ec4053_1551_1_62

@[reducible] noncomputable def ec4053_1551_1_422 :
    Nat :=
  Nat.mul (nat_lit 10) ec4053_1551_1_365

@[reducible] noncomputable def ec4053_1551_1_424 :
    Nat :=
  ec4053_1551_1_278 ec4053_1551_1_62

@[reducible] noncomputable def ec4053_1551_1_433 :
    Nat :=
  ec4053_1551_1_279 ec4053_1551_1_142

@[reducible] noncomputable def ec4053_1551_1_435 :
    Nat :=
  ec4053_1551_1_278 ec4053_1551_1_142

@[reducible] noncomputable def ec4053_1551_1_474 :
    Nat :=
  Nat.add ec4053_1551_1_310 ec4053_1551_1_378

@[reducible] noncomputable def ec4053_1551_1_476 :
    Nat :=
  Nat.add ec4053_1551_1_382 ec4053_1551_1_299

@[reducible] noncomputable def ec4053_1551_1_479 :
    Nat :=
  Nat.add ec4053_1551_1_364 ec4053_1551_1_304

@[reducible] noncomputable def ec4053_1551_1_494 :
    Nat :=
  Nat.add ec4053_1551_1_288 ec4053_1551_1_410

@[reducible] noncomputable def ec4053_1551_1_500 :
    Nat :=
  ec4053_1551_1_19 ec4053_1551_1_476

@[reducible] noncomputable def ec4053_1551_1_505 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 65535)) ec4053_1551_1_474

@[reducible] noncomputable def ec4053_1551_1_511 :
    Nat :=
  Nat.add ec4053_1551_1_366 ec4053_1551_1_416

@[reducible] noncomputable def ec4053_1551_1_514 :
    Nat :=
  Nat.add ec4053_1551_1_422 ec4053_1551_1_362

@[reducible] noncomputable def ec4053_1551_1_521 :
    Nat :=
  ec4053_1551_1_19 ec4053_1551_1_494

@[reducible] noncomputable def ec4053_1551_1_529 :
    Nat :=
  Nat.add ec4053_1551_1_395 ec4053_1551_1_433

@[reducible] noncomputable def ec4053_1551_1_533 :
    Nat :=
  ec4053_1551_1_19 ec4053_1551_1_511

theorem ec4053_1551_1_551 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LE.le.{0} Real Real.instLE (ec4053_1551_1_169 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_1551_1_461 g) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_1551_1_169 g) (ec4053_1551_1_461 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4053_1551_1_169 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec4053_1551_1_461 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_1551_1_169 g) (ec4053_1551_1_461 g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_1551_1_169 g) → @LE.le.{0} Real Real.instLE (ec4053_1551_1_169 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_1551_1_169 g) (ec4053_1551_1_461 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_1551_1_461 g) → @LE.le.{0} Real Real.instLE (ec4053_1551_1_461 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_1551_1_169 g) (ec4053_1551_1_461 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_1551_1_169 g) (ec4053_1551_1_461 g)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_1551_1_169 g) (ec4053_1551_1_461 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4053_1551_1_169 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4053_1551_1_461 g)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_1551_1_169 g) (ec4053_1551_1_461 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_1551_1_169 g) (ec4053_1551_1_461 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4053_1551_1_169 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4053_1551_1_461 g)))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec4053_1551_1_169 g) (ec4053_1551_1_461 g)).2.2.2.2.2.2

@[reducible] noncomputable def ec4053_1551_1_575 :
    Nat :=
  Nat.add ec4053_1551_1_381 ec4053_1551_1_479

@[reducible] noncomputable def ec4053_1551_1_598 :
    Nat :=
  ec4053_1551_1_44 ec4053_1551_1_575

theorem ec4053_1551_1_603 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec4053_1551_1_92 ec4053_1551_1_557 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec4053_1551_1_92 ec4053_1551_1_557) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_92 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec4053_1551_1_92 ec4053_1551_1_557

theorem ec4053_1551_1_606 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec4053_1551_1_92 ec4053_1551_1_557 ec4053_1551_1_92 ec4053_1551_1_557 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec4053_1551_1_92 ec4053_1551_1_557

theorem ec4053_1551_1_608 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec4053_1551_1_92 ec4053_1551_1_557 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec4053_1551_1_92 ec4053_1551_1_557) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_92 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec4053_1551_1_92 ec4053_1551_1_557

@[reducible] noncomputable def ec4053_1551_1_609 :
    Nat :=
  Nat.add ec4053_1551_1_521 ec4053_1551_1_403

theorem ec4053_1551_1_610 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_1551_1_604 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_1551_1_604 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec4053_1551_1_604

theorem ec4053_1551_1_611 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_1551_1_604 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_1551_1_604 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec4053_1551_1_604

@[reducible] noncomputable def ec4053_1551_1_618 :
    Nat :=
  Nat.add ec4053_1551_1_424 ec4053_1551_1_529

@[reducible] noncomputable def ec4053_1551_1_635 :
    Nat :=
  ec4053_1551_1_19 ec4053_1551_1_618

theorem ec4053_1551_1_705 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec4053_1551_1_87 (ec4053_1551_1_649 g) ec4053_1551_1_87 (ec4053_1551_1_649 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 52) ec4053_1551_1_87 (ec4053_1551_1_649 g)

theorem ec4053_1551_1_706 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec4053_1551_1_87 (ec4053_1551_1_649 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec4053_1551_1_87 (ec4053_1551_1_649 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_87 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 52) ec4053_1551_1_87 (ec4053_1551_1_649 g)

theorem ec4053_1551_1_710 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec4053_1551_1_87 (ec4053_1551_1_649 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec4053_1551_1_87 (ec4053_1551_1_649 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_87 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 52) ec4053_1551_1_87 (ec4053_1551_1_649 g)

theorem ec4053_1551_1_712 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_711 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_711 g) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_711 g) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4053_1551_1_711 g)

theorem ec4053_1551_1_730 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) ec4053_1551_1_502 (ec4053_1551_1_570 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec4053_1551_1_502 (ec4053_1551_1_570 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule ec4053_1551_1_502 (ec4053_1551_1_570 g)

@[reducible] noncomputable def ec4053_1551_1_759 :
    Nat :=
  Nat.add ec4053_1551_1_533 ec4053_1551_1_635

theorem ec4053_1551_1_766 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 59638170120) ec4053_1551_1_129 (ec4053_1551_1_758 g) ec4053_1551_1_129 (ec4053_1551_1_758 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 59638170120) ec4053_1551_1_129 (ec4053_1551_1_758 g)

theorem ec4053_1551_1_767 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 59638170120) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 59638170120) ec4053_1551_1_129 (ec4053_1551_1_758 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59638170120) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 59638170120) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 59638170120) ec4053_1551_1_129 (ec4053_1551_1_758 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 59638170120) ec4053_1551_1_129 (ec4053_1551_1_758 g)

theorem ec4053_1551_1_769 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 59638170120) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 59638170120) ec4053_1551_1_129 (ec4053_1551_1_758 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59638170120) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 59638170120) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 59638170120) ec4053_1551_1_129 (ec4053_1551_1_758 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_129 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 59638170120) ec4053_1551_1_129 (ec4053_1551_1_758 g)

theorem ec4053_1551_1_770 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 59638170120) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 59638170120) ec4053_1551_1_129 (ec4053_1551_1_758 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59638170120) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 59638170120) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 59638170120) ec4053_1551_1_129 (ec4053_1551_1_758 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_129 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 59638170120) ec4053_1551_1_129 (ec4053_1551_1_758 g)

theorem ec4053_1551_1_771 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_768 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_768 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec4053_1551_1_768 g)

theorem ec4053_1551_1_772 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_768 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_768 g) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_768 g) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4053_1551_1_768 g)

theorem ec4053_1551_1_773 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_768 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_768 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4053_1551_1_768 g)

theorem ec4053_1551_1_774 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_768 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_768 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_768 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4053_1551_1_768 g)

theorem ec4053_1551_1_775 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_768 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_768 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4053_1551_1_768 g)

theorem ec4053_1551_1_809 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec4053_1551_1_92 ec4053_1551_1_557 ec4053_1551_1_48 ec4053_1551_1_312 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec4053_1551_1_92 ec4053_1551_1_557 ec4053_1551_1_48 ec4053_1551_1_453 ec4053_1551_1_312 ec4053_1551_1_606

theorem ec4053_1551_1_842 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec4053_1551_1_87 (ec4053_1551_1_649 g) ec4053_1551_1_45 ec4053_1551_1_329 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 52) ec4053_1551_1_87 (ec4053_1551_1_649 g) ec4053_1551_1_45 (ec4053_1551_1_570 g) ec4053_1551_1_329 (ec4053_1551_1_705 g)

theorem ec4053_1551_1_843 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5963817080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5963817080) ec4053_1551_1_211 (ec4053_1551_1_834 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5963817080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5963817080) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5963817080) ec4053_1551_1_211 (ec4053_1551_1_834 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_211 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5963817080) ec4053_1551_1_211 (ec4053_1551_1_834 g)

theorem ec4053_1551_1_844 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 160) ec4053_1551_1_264 (ec4053_1551_1_835 g) ec4053_1551_1_264 (ec4053_1551_1_835 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 160) ec4053_1551_1_264 (ec4053_1551_1_835 g)

theorem ec4053_1551_1_845 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5963817080) ec4053_1551_1_211 (ec4053_1551_1_834 g) ec4053_1551_1_211 (ec4053_1551_1_834 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5963817080) ec4053_1551_1_211 (ec4053_1551_1_834 g)

theorem ec4053_1551_1_846 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 160) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 160) ec4053_1551_1_264 (ec4053_1551_1_835 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 160) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 160) ec4053_1551_1_264 (ec4053_1551_1_835 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_264 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 160) ec4053_1551_1_264 (ec4053_1551_1_835 g)

theorem ec4053_1551_1_847 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 160) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 160) ec4053_1551_1_264 (ec4053_1551_1_835 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 160) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 160) ec4053_1551_1_264 (ec4053_1551_1_835 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_264 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 160) ec4053_1551_1_264 (ec4053_1551_1_835 g)

theorem ec4053_1551_1_848 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5963817080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5963817080) ec4053_1551_1_211 (ec4053_1551_1_834 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5963817080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5963817080) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5963817080) ec4053_1551_1_211 (ec4053_1551_1_834 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_211 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5963817080) ec4053_1551_1_211 (ec4053_1551_1_834 g)

theorem ec4053_1551_1_849 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5963817080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5963817080) ec4053_1551_1_211 (ec4053_1551_1_834 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5963817080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5963817080) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5963817080) ec4053_1551_1_211 (ec4053_1551_1_834 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5963817080) ec4053_1551_1_211 (ec4053_1551_1_834 g)

theorem ec4053_1551_1_852 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 160) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 160) ec4053_1551_1_264 (ec4053_1551_1_835 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 160) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 160) ec4053_1551_1_264 (ec4053_1551_1_835 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 160) ec4053_1551_1_264 (ec4053_1551_1_835 g)

theorem ec4053_1551_1_853 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_851 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_851 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4053_1551_1_851 g)

theorem ec4053_1551_1_854 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_851 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_851 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_851 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4053_1551_1_851 g)

theorem ec4053_1551_1_855 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_850 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_850 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4053_1551_1_850 g)

theorem ec4053_1551_1_856 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_851 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_851 g) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_851 g) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4053_1551_1_851 g)

theorem ec4053_1551_1_857 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_850 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_850 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4053_1551_1_850 g)

theorem ec4053_1551_1_858 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_850 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_850 g) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_850 g) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4053_1551_1_850 g)

theorem ec4053_1551_1_859 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_851 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_851 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4053_1551_1_851 g)

theorem ec4053_1551_1_860 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_850 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_850 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_850 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4053_1551_1_850 g)

theorem ec4053_1551_1_861 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38453641472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38453641472) ec4053_1551_1_140 (ec4053_1551_1_840 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38453641472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38453641472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38453641472) ec4053_1551_1_140 (ec4053_1551_1_840 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_140 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 38453641472) ec4053_1551_1_140 (ec4053_1551_1_840 g)

theorem ec4053_1551_1_862 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38453641472) ec4053_1551_1_140 (ec4053_1551_1_840 g) ec4053_1551_1_140 (ec4053_1551_1_840 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 38453641472) ec4053_1551_1_140 (ec4053_1551_1_840 g)

theorem ec4053_1551_1_864 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38453641472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38453641472) ec4053_1551_1_140 (ec4053_1551_1_840 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38453641472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38453641472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38453641472) ec4053_1551_1_140 (ec4053_1551_1_840 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_140 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 38453641472) ec4053_1551_1_140 (ec4053_1551_1_840 g)

theorem ec4053_1551_1_865 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38453641472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38453641472) ec4053_1551_1_140 (ec4053_1551_1_840 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38453641472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38453641472) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38453641472) ec4053_1551_1_140 (ec4053_1551_1_840 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 38453641472) ec4053_1551_1_140 (ec4053_1551_1_840 g)

theorem ec4053_1551_1_866 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_863 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_863 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4053_1551_1_863 g)

theorem ec4053_1551_1_867 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_863 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_863 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec4053_1551_1_863 g)

theorem ec4053_1551_1_868 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_863 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_863 g) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_863 g) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4053_1551_1_863 g)

theorem ec4053_1551_1_869 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_863 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_863 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4053_1551_1_863 g)

theorem ec4053_1551_1_874 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_851 g) ec4053_1551_1_100 ec4053_1551_1_333 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_851 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec4053_1551_1_100) (Nat.mul n ec4053_1551_1_333) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec4053_1551_1_851 g) ec4053_1551_1_100 ec4053_1551_1_333

theorem ec4053_1551_1_876 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_863 g) ec4053_1551_1_100 ec4053_1551_1_255 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_863 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec4053_1551_1_100) (Nat.mul n ec4053_1551_1_255) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_867 g ec4053_1551_1_100 ec4053_1551_1_255

theorem ec4053_1551_1_890 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 59638170120) ec4053_1551_1_129 (ec4053_1551_1_758 g) ec4053_1551_1_90 ec4053_1551_1_559 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_767 g ec4053_1551_1_90 (ec4053_1551_1_570 g) ec4053_1551_1_559 (ec4053_1551_1_766 g)

theorem ec4053_1551_1_905 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 59638170120) ec4053_1551_1_129 (ec4053_1551_1_758 g) ec4053_1551_1_22 ec4053_1551_1_334 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_767 g ec4053_1551_1_22 ec4053_1551_1_453 ec4053_1551_1_334 (ec4053_1551_1_890 g)

theorem ec4053_1551_1_913 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 59638170120) ec4053_1551_1_129 (ec4053_1551_1_758 g)) ec4053_1551_1_100 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_129 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_770 g (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 59638170120)) (ec4053_1551_1_905 g)

theorem ec4053_1551_1_914 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 160) ec4053_1551_1_264 (ec4053_1551_1_835 g) ec4053_1551_1_131 (ec4053_1551_1_807 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_852 g ec4053_1551_1_131 (ec4053_1551_1_570 g) (ec4053_1551_1_807 g) (ec4053_1551_1_844 g)

theorem ec4053_1551_1_915 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5963817080) ec4053_1551_1_211 (ec4053_1551_1_834 g) ec4053_1551_1_142 (ec4053_1551_1_806 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_849 g ec4053_1551_1_142 (ec4053_1551_1_570 g) (ec4053_1551_1_806 g) (ec4053_1551_1_845 g)

theorem ec4053_1551_1_917 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38453641472) ec4053_1551_1_140 (ec4053_1551_1_840 g) ec4053_1551_1_69 (ec4053_1551_1_765 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_865 g ec4053_1551_1_69 (ec4053_1551_1_734 g) (ec4053_1551_1_765 g) (ec4053_1551_1_862 g)

theorem ec4053_1551_1_938 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38453641472) ec4053_1551_1_140 (ec4053_1551_1_840 g) ec4053_1551_1_7 ec4053_1551_1_323 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_865 g ec4053_1551_1_7 (ec4053_1551_1_749 g) ec4053_1551_1_323 (ec4053_1551_1_917 g)

theorem ec4053_1551_1_939 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 160) ec4053_1551_1_264 (ec4053_1551_1_835 g) ec4053_1551_1_97 ec4053_1551_1_566 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_852 g ec4053_1551_1_97 (ec4053_1551_1_734 g) ec4053_1551_1_566 (ec4053_1551_1_914 g)

theorem ec4053_1551_1_940 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5963817080) ec4053_1551_1_211 (ec4053_1551_1_834 g) ec4053_1551_1_62 ec4053_1551_1_565 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_849 g ec4053_1551_1_62 (ec4053_1551_1_734 g) ec4053_1551_1_565 (ec4053_1551_1_915 g)

theorem ec4053_1551_1_942 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38453641472) ec4053_1551_1_140 (ec4053_1551_1_840 g)) ec4053_1551_1_100 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_140 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_861 g (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 38453641472)) (ec4053_1551_1_938 g)

theorem ec4053_1551_1_943 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5963817080) ec4053_1551_1_211 (ec4053_1551_1_834 g) ec4053_1551_1_0 ec4053_1551_1_346 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_849 g ec4053_1551_1_0 ec4053_1551_1_453 ec4053_1551_1_346 (ec4053_1551_1_940 g)

theorem ec4053_1551_1_944 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 160) ec4053_1551_1_264 (ec4053_1551_1_835 g) ec4053_1551_1_39 ec4053_1551_1_343 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_852 g ec4053_1551_1_39 ec4053_1551_1_453 ec4053_1551_1_343 (ec4053_1551_1_939 g)

theorem ec4053_1551_1_946 :
    @LT.lt.{0} Real Real.instLT ec4053_1551_1_460 ec4053_1551_1_198 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec4053_1551_1_92 ec4053_1551_1_557 (Nat.add ec4053_1551_1_303 ec4053_1551_1_212) ec4053_1551_1_460 ec4053_1551_1_198 (Nat.mul (nat_lit 10) ec4053_1551_1_262) (Nat.mul (nat_lit 7) ec4053_1551_1_148) (ec4053_1551_1_610 ec4053_1551_1_453 ec4053_1551_1_262 (nat_lit 10) (ec4053_1551_1_603 ec4053_1551_1_48 ec4053_1551_1_453 ec4053_1551_1_312 ec4053_1551_1_606)) (ec4053_1551_1_611 ec4053_1551_1_100 ec4053_1551_1_148 (nat_lit 7) (ec4053_1551_1_608 (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec4053_1551_1_809)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec4053_1551_1_604 ec4053_1551_1_468 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec4053_1551_1_100) ec4053_1551_1_303 ec4053_1551_1_212 (ec4053_1551_1_611 ec4053_1551_1_453 ec4053_1551_1_237 (nat_lit 100) (ec4053_1551_1_608 ec4053_1551_1_48 ec4053_1551_1_453 ec4053_1551_1_312 ec4053_1551_1_606)) (ec4053_1551_1_610 ec4053_1551_1_100 ec4053_1551_1_154 (nat_lit 70) (ec4053_1551_1_603 (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec4053_1551_1_809)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

theorem ec4053_1551_1_947 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 160) ec4053_1551_1_264 (ec4053_1551_1_835 g)) ec4053_1551_1_100 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_264 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_847 g (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 160)) (ec4053_1551_1_944 g)

theorem ec4053_1551_1_948 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5963817080) ec4053_1551_1_211 (ec4053_1551_1_834 g)) ec4053_1551_1_100 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_211 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_843 g (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5963817080)) (ec4053_1551_1_943 g)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_GainBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gain costs are controlled

If finitely many charts and their Jacobians are represented by field elements
on the smaller internal field, the gain cost computed there is controlled after
pulling to the bigger internal field where the arithmetic limit is formed.
-/

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer

lemma Controlled.fold_sup {A : Type*} [AddCommGroup A] [Lattice A]
    [IsOrderedAddMonoid A] {d x : A} {ι : Type*} {s : Finset ι} {u : ι → A}
    (hx : Controlled d x) (hu : ∀ i ∈ s, Controlled d (u i)) :
    Controlled d (s.fold max x u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    rw [Finset.fold_insert hi]
    exact (hu i (Finset.mem_insert_self ..)).sup
      (ih fun j hj => hu j (Finset.mem_insert_of_mem hj))

namespace Limit

variable {C : Type*} {M : ManySortedModel C} [M.Basic]
variable {N : Fam C} [∀ c, Field (N c)] [∀ c, NumberField (N c)] [M.NumberFieldTheory N]
variable {E : Type} [Field E] {H : M.R} {φ : E →+* M.ty N} (ℓ : Limit H φ)
variable {F : Fam C} [∀ c, Field (F c)] [∀ c, NumberField (F c)] [M.NumberFieldTheory F]
variable [Embeds F N] [M.NFHom F N] (σ : M.Hom F N)

lemma ctrl_pull_logAbs {x} (h : ∃ z, φ z = σ x) :
    Controlled ℓ.scl (σ.pull (M.logAbs x)) := by
  obtain ⟨z, hz⟩ := h
  rw [σ.pull_logAbs, ← hz]
  exact ℓ.ctrl z

end Limit

end OAI.NumberTheory.EffectiveVojta.Transfer
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_GaloisAction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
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

structure Symmetry (M : ManySortedModel C) [M.Basic] [M.NumberFieldTheory N] where
  G : Type
  [group : Group G]
  [finite : Finite G]
  [act : MulSemiringAction G (M.ty N)]
  e : G → M.Hom F N
  smul_e (g h x) : g • e h x = e (g * h) x
  e_rat (g q) : e g (M.ratHom F q) = M.ratHom N q
  height_smul (g : G) (x : M.ty N) : M.height (g • x) = M.height x
  fixed (x : M.ty N) : (∀ g : G, g • x = x) ↔ x ∈ Set.range (M.ratHom N)
  lift (g : G) (x : M.ty N) (h : ∀ j : G, (∀ a, j • e g a = e g a) → j • x = x) :
    x ∈ Set.range (e g)

attribute [instance] Symmetry.group Symmetry.finite Symmetry.act

namespace Galois

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
abbrev gal : Fam C where
  tag := .join ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 462419421060751030391200350) (instOfNatNat (nat_lit 462419421060751030391200350))))) N.tag
  ty c := N c ≃ₐ[ℚ] N c
  nonempty _ := ⟨1⟩

variable {N} {M : ManySortedModel C}

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
local instance : SMul (M.ty (gal N)) (M.ty N) where
  smul g x :=
    M.fn ((@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Transfer.Galois.gal C N _ _) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C N N))) ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 67074345622188335617153626) (instOfNatNat (nat_lit 67074345622188335617153626))))) (fun c (g : N c ≃ₐ[ℚ] N c) x => g x) g x

variable (N)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_0 :
    (C : Type u) → OAI.NumberTheory.EffectiveVojta.Fam.{u} C → List.{max u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → List.{max u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) :=
  fun (C : Type u) ↦ @List.cons.{max u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_1 :
    Semiring.{0} NNRat :=
  @CommSemiring.toSemiring.{0} NNRat instCommSemiringNNRat

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_2 :
    (C : Type u) → OAI.NumberTheory.EffectiveVojta.Fam.{u} C → C → Type :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_3 :
    {E : Type} → (inst : Field.{0} E) → (inst_1 : @Algebra.{0, 0} Rat E (@Semifield.toCommSemiring.{0} Rat (@Field.toSemifield.{0} Rat Rat.instField)) (@CommSemiring.toSemiring.{0} E (@Semifield.toCommSemiring.{0} E (@Field.toSemifield.{0} E inst)))) → @IntermediateField.{0, 0} Rat E Rat.instField inst inst_1 → @Subgroup.{0} (@AlgEquiv.{0, 0, 0} Rat E E (@Semifield.toCommSemiring.{0} Rat (@Field.toSemifield.{0} Rat Rat.instField)) (@CommSemiring.toSemiring.{0} E (@Semifield.toCommSemiring.{0} E (@Field.toSemifield.{0} E inst))) (@CommSemiring.toSemiring.{0} E (@Semifield.toCommSemiring.{0} E (@Field.toSemifield.{0} E inst))) inst_1 inst_1) (@AlgEquiv.aut.{0, 0} Rat E (@Semifield.toCommSemiring.{0} Rat (@Field.toSemifield.{0} Rat Rat.instField)) (@CommSemiring.toSemiring.{0} E (@Semifield.toCommSemiring.{0} E (@Field.toSemifield.{0} E inst))) inst_1) :=
  @IntermediateField.fixingSubgroup.{0, 0} Rat Rat.instField

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_4 :
    (C : Type u) → OAI.NumberTheory.EffectiveVojta.Fam.{u} C → C → Type :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_5 :
    (C : Type u) → List.{max u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) :=
  fun (C : Type u) ↦ @List.nil.{max u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_6 :
    Semiring.{0} Rat :=
  @CommSemiring.toSemiring.{0} Rat Rat.commSemiring

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_7 :
    (C : Type u) → OAI.NumberTheory.EffectiveVojta.Fam.{u} C → OAI.NumberTheory.EffectiveVojta.Fam.{u} C → OAI.NumberTheory.EffectiveVojta.Fam.{u} C :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C N

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_8 :
    (C : Type u) → C → Type :=
  fun (C : Type u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_9 :
    (C : Type u) → OAI.NumberTheory.EffectiveVojta.Fam.{u} C → List.{max u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → List.{max u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) ↦ ec23990_3402_1_0.{u} C N

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_10 :
    (C : Type u) → OAI.NumberTheory.EffectiveVojta.Fam.{u} C → OAI.NumberTheory.EffectiveVojta.Fam.{u} C :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) ↦ ec23990_3402_1_7.{u} C N N

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_11 :
    (C : Type u) → OAI.NumberTheory.EffectiveVojta.Fam.{u} C → OAI.NumberTheory.EffectiveVojta.Fam.{u} C → OAI.NumberTheory.EffectiveVojta.Fam.{u} C :=
  fun (C : Type u) (F N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C F N

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_12 :
    (C : Type u) → OAI.NumberTheory.EffectiveVojta.Fam.{u} C → OAI.NumberTheory.EffectiveVojta.Fam.{u} C :=
  fun (C : Type u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_13 :
    (C : Type u) → OAI.NumberTheory.EffectiveVojta.Fam.{u} C → List.{max u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → List.{max u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) ↦ ec23990_3402_1_0.{u} C F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_14 :
    (C : Type u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{u} C (ec23990_3402_1_5.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{u} C (ec23990_3402_1_5.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{u} C (ec23990_3402_1_5.{u} C) :=
  fun (C : Type u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and.{u} C (ec23990_3402_1_5.{u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_16 :
    (C : Type u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{u} C (@List.cons.{max 1 u} (OAI.NumberTheory.EffectiveVojta.Fam.{u} C) A (ec23990_3402_1_5.{u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{u} C (ec23990_3402_1_5.{u} C) :=
  fun (C : Type u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{u} C (ec23990_3402_1_5.{u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_18 :
    CommSemiring.{0} Rat :=
  @Semifield.toCommSemiring.{0} Rat (@Field.toSemifield.{0} Rat Rat.instField)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_19 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → {M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C} → SMul.{0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Galois.gal.{u} C N ec_h2 ec_h3)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M N) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Galois.instSMulTyGal.{u} C N ec_h2 ec_h3

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_20 :
    (C : Type u) → OAI.NumberTheory.EffectiveVojta.Fam.{u} C → OAI.NumberTheory.EffectiveVojta.Fam.{u} C :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) ↦ ec23990_3402_1_12.{u} C F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_21 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → OAI.NumberTheory.EffectiveVojta.Fam.{u} C :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Galois.gal.{u} C N ec_h2 ec_h3

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_23 :
    (C : Type u) → OAI.NumberTheory.EffectiveVojta.Fam.{u} C → OAI.NumberTheory.EffectiveVojta.Fam.{u} C :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) ↦ ec23990_3402_1_12.{u} C N

end Galois

end OAI.NumberTheory.EffectiveVojta.Transfer
end
end
end


