-- Prove2me | Definitions.hex_18.hex_be.Def_OAIQ846ER048
-- name    : OAIQ846ER048
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T14:59:31.195949+00:00
-- url     : https://prove2.me/theorems/18be94f1-8b9e-54cf-a4f4-ba674adefbde
-- title:
--   Definitions bundle OAIQ846ER048 of the split of OpenAI, The extended Riemann hypothesis for Dedekind zeta functions
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction`, `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction` and `OAI.NumberTheory.ERH.extended_riemann_hypothesis`, carved from OpenAI's openai/math development (OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions*, OpenAI Math Release, December 11, 2026, result family 384, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 20 declarations of OpenAI's Lean: 8 definitions, 2 instances and 10 theorems. The definitions and types are `OAI.NumberTheory.Transcendence.Arith.Adele.FinIntegral`, `OAI.NumberTheory.Transcendence.Arith.Adele.decay`, `OAI.NumberTheory.Transcendence.Arith.Adele.height`, `OAI.NumberTheory.Transcendence.Arith.Place.dualBall`, `OAI.NumberTheory.Transcendence.Arith.Place.dx`, `OAI.NumberTheory.Transcendence.Arith.Place.finDx`, `OAI.NumberTheory.Transcendence.Arith.Place.invCube`, `OAI.NumberTheory.Transcendence.Arith.Thesis.ArchPart.denomBound`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`Transcendence_Arith_Thesis_Global`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Thesis/Global.lean), [`Transcendence_Arith_Thesis_Growth`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Thesis/Growth.lean), [`Transcendence_Arith_Thesis_Local`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Thesis/Local.lean), [`Transcendence_Arith_Thesis_LocalHaar`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Thesis/LocalHaar.lean), [`Transcendence_Arith_Thesis_Psi`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Thesis/Psi.lean).
--
--   **Imports.** It imports the bundle `OAIQ846ER047` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ846ER049`.
-- source:
--   OpenAI, The extended Riemann hypothesis for Dedekind zeta functions, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 384; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.Petersson
import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Topology.Algebra.RestrictedProduct.Units
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Definitions.hex_1c.hex_1f.Def_OAIQ846ER047

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Local
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local instance] OAI.circleMeasurableSpace OAI.circleBorelSpace

/-! # Local Fourier data

The additive character ψ (positive sign at infinity), module and Haar measures,
Fourier with negative sign and self-dual normalization, and test functions.
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

open Thesis

namespace Place

variable (v : Place K)

/-- Annihilator of the unit ball. -/
def dualBall : Set v.Completion :=
  {x | ∀ y : v.Completion, ‖y‖ ≤ 1 → v.psi (x*y) = 1}

def finDx : Measure v.Completion :=
  let μ : Measure v.Completion := Measure.addHaar
  let c := (Real.sqrt (μ.real (Metric.closedBall 0 1) * μ.real v.dualBall))⁻¹
  ENNReal.ofReal (positiveOrOne c) • μ

/-- Self-dual additive Haar measure. -/
def dx : Measure v.Completion :=
  match v with
  | .fin w => (fin w).finDx
  | .inf w =>
    if h : w.IsReal then
      Measure.map (Infinity.equivReal h).symm volume
    else
      Measure.map (Infinity.equivComplex (InfinitePlace.not_isReal_iff_isComplex.mp h)).symm
        ((2 : ENNReal) • volume)

end Place
end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Global
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Global tests and twists

Tests here are pure tensors, basic at almost every place.
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

open Function

namespace Adele

instance instMeasurableSpace : MeasurableSpace (Adele K) := borel _
instance instBorelSpace : BorelSpace (Adele K) := ⟨rfl⟩

/-- Product of local size bounds. -/
def height (x : Adele K) : ℝ := ∏ᶠ v, max 1 (Place.moduleCharacter v (x v))

end Adele

open Thesis

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_LocalHaar
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local Haar module

Scaling of `dx` by the module character, normalization of `dmul`. Also local integrability
and estimates for height and Mellin integrals via contraction.
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith.Place

variable {K : Type*} [Field K] [NumberField K]

open scoped Pointwise NNReal ENNReal
open Metric Thesis

variable (v : Place K)

/-! ## Local integrability and estimates -/

def invCube (x : v.Completion) : ℝ :=
  (max 1 (v.moduleCharacter x) ^ 3)⁻¹

@[fun_prop] lemma continuous_invCube : Continuous v.invCube := by
  unfold invCube
  exact Continuous.inv₀ (by fun_prop) (fun x => by positivity)

end OAI.NumberTheory.Transcendence.Arith.Place
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Psi
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.map_diag _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_ratEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.ratEquiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Global additive character and separation

We use archimedean coordinates given by ordinary field trace; they suffice to
prove separation modulo the principal adeles and boundedness of local dual
balls. Also prove existence of compact representatives.
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

open Function

namespace Thesis

namespace ArchPart

open Place.Infinity

lemma tr_diag (x : K) :
    tr (algebraMap K (ArchPart K) x) = Algebra.trace ℚ K x := by
  have emb : (Algebra.trace ℚ K x : ℝ) = ∑ σ : K →+* ℂ, (σ x).re := by
    have h := trace_eq_sum_embeddings (K := ℚ) (x := x) ℂ
    rw [← (RingHom.equivRatAlgHom K ℂ).sum_comp (fun σ => σ x)] at h
    simpa using congrArg Complex.re h
  rw [emb, tr, ← Finset.sum_fiberwise _ InfinitePlace.mk (fun σ => (σ x).re)]
  refine Finset.sum_congr rfl fun w _ => ?_
  change _ * (embedding w (algebraMap K _ x)).re = _
  rw [embedding_algebraMap, ← InfinitePlace.card_filter_mk_eq w, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun σ h => ?_
  rw [← (Finset.mem_filter.mp h).2]
  rcases InfinitePlace.embedding_mk_eq σ with h|h
  · rw [h]
  · rw [h]; rfl

set_option maxHeartbeats 1000000 in
lemma expand {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℚ K) (x : ArchPart K) :
    ∑ i, tr (x * algebraMap K _ (b i)) • algebraMap K _ (b.traceDual i) = x := by
  refine (Place.denseRange_algebraMap_pi Place.inf_injective).induction_on x
    (isClosed_eq (by fun_prop) continuous_id) ?_
  intro y
  have e := congrArg (algebraMap K (ArchPart K)) (b.traceDual.sum_repr y)
  simpa only [← map_mul, tr_diag, map_sum, Module.Basis.traceDual_repr_apply,
    Algebra.traceForm_apply, map_rat_smul, Rat.cast_smul_eq_qsmul] using e

def denomBound (v : FinPlace K) : ℝ :=
  max 1 (⨆ i, v.abv ((integralBasis K).traceDual i))

lemma one_le_denomBound (v : FinPlace K) : 1 ≤ denomBound v := le_max_left ..

end ArchPart

end Thesis
open Thesis

namespace Adele

@[simp] lemma psi_diag (x : K) : psi (algebraMap K (Adele K) x) = 1 := by
  rw [psi_of_congruent _ x, AlgHom.commutes, ArchPart.tr_diag, sub_self, AddChar.map_zero_eq_one]
  intro v
  simp

/-- Integral at all finite places. -/
def FinIntegral (x : Adele K) : Prop :=
  ∀ v : FinPlace K, ‖x (.fin v)‖ ≤ 1

variable {x y : Adele K}

lemma exists_finIntegral (x : Adele K) :
    ∃ a : K, FinIntegral (x - algebraMap K _ a) := by
  obtain ⟨a,h⟩ := exists_congruent _ x.eventually_norm_le_fin
  exact ⟨a, fun v => (norm_sub_rev ..).trans_le (h v)⟩

lemma finIntegral_diag (a : 𝓞 K) :
    FinIntegral (algebraMap K (Adele K) (a : K)) := by
  intro v
  simpa using v.abv_le_one a

lemma FinIntegral.mul (hx : FinIntegral x) (hy : FinIntegral y) :
    FinIntegral (x*y) := fun v =>
  (norm_mul ..).trans_le ((mul_le_of_le_one_left (norm_nonneg _) (hx v)).trans (hy v))

lemma FinIntegral.psi_eq (hx : FinIntegral x) : psi x = phase (ArchPart.tr (archPart x)) := by
  rw [psi_of_congruent _ 0]
  · simp
  intro v
  simpa using hx v

end Adele

namespace Place

open Metric

variable (w : FinPlace K)

lemma closedBall_subset_dualBall :
    closedBall 0 1 ⊆ (fin w).dualBall := by
  intro x hx y hy
  have hx' : ‖x‖ ≤ 1 := by simpa using hx
  exact psi_fin_eq_one w _ ((norm_mul ..).trans_le ((mul_le_of_le_one_left (norm_nonneg _) hx').trans hy))

end Place
end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Growth
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Adelic growth and summability
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

namespace Adele

open Place

def decay (x : Adele K) : ℝ := (x.height ^ 3)⁻¹

end Adele
end OAI.NumberTheory.Transcendence.Arith
end
end
end


