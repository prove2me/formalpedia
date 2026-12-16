-- Prove2me | Definitions.hex_e6.hex_56.Def_OAIQ844VE047
-- name    : OAIQ844VE047
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T16:56:59.848553+00:00
-- url     : https://prove2.me/theorems/e6567e30-7a9c-5f6b-965f-116bcea21c20
-- title:
--   Definitions bundle OAIQ844VE047 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 112 declarations of OpenAI's Lean: 22 definitions, 1 inductive type or structure, 4 instances and 85 theorems. The definitions and types are `OAI.NumberTheory.ABC.HeightPrice.Bound`, `OAI.NumberTheory.ABC.HeightPrice.Patched`, `OAI.NumberTheory.ABC.HeightPrice.blend`, `OAI.NumberTheory.ABC.HeightPrice.overhead`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.append_list`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.arch`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.length_list`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.mask`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.mean`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.onSupport`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ram`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Jet`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Pair`, `OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.arch`, `OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.mask`, `OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.onSupport`, `OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.prime`, `OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.pull`, `OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.ram`, `OAI.NumberTheory.Transcendence.Arith.FinPlace.idealOfBox`, `OAI.NumberTheory.Transcendence.Arith.PPlace.map`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `ABC_Cost_UpperRecovery`, `ABC_HeightPrice_Glue`, `ABC_HeightPrice_Height`, `ABC_HeightPrice_Menu`, `ABC_HeightPrice_Offers`, `ABC_HeightPrice_Patched`, `EffectiveVojta_ManySortedModel_Arithmetic`, `EffectiveVojta_ManySortedModel_FieldOperations`, `EffectiveVojta_ManySortedModel_TupleTransfer`, `EffectiveVojta_Transfer_JetTransfer`, `EffectiveVojta_Transfer_StandardNumberField`, `ExtendedRiemannHypothesis_Price_Height_Amp`, `ExtendedRiemannHypothesis_Price_Height_Arithmetic`, `Transcendence_Arith_Adelic_Basic`, `Transcendence_Arith_AlgHeight_Basic`, `Transcendence_Arith_AlgHeight_Logs`, `Transcendence_Arith_AlgHeight_Operations`, `Transcendence_Arith_Gauge_Minkowski`, `Transcendence_Arith_Gauge_NFLaws`, `Transcendence_Arith_Place_Approx`, `Transcendence_Arith_Place_Budget`, `Vojta_Geometry_ArithmeticJacobian_Ramification`, `Vojta_Geometry_ArithmeticLimit_Construction`.
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE020`, `OAIQ844VE021`, `OAIQ844VE022` and `OAIQ844VE023` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE073`, `OAIQ844VE076`, `OAIQ844VE086`, `OAIQ844VE099` and `OAIQ844VE100`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.StandardPart
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Image
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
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
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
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
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.UrysohnsLemma
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_dd.hex_59.Def_OAIQ844VE020
import Definitions.hex_e3.hex_d3.Def_OAIQ844VE021
import Definitions.hex_f1.hex_2b.Def_OAIQ844VE022
import Definitions.hex_6f.hex_3b.Def_OAIQ844VE023

section
-- module Solutions.OAIQ844VE.ABC_Cost_UpperRecovery
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.radius_span _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Recovery from finite price comparison

Provides the residue comparison of §9 (`prices:residue`) in the form
of Recovery, suited to a one-sided proof. For the comparison we only
require recovery of the cold price on just one fixed integral tensor T,
augmented with a wire whose size can vary with residue characteristic p.
All other transfers needed in the application are *upper bounds* in
the residue field.

At our fixed (high) thermal parameter, the finite price comparison ProductFormulaAt
lets us select, at all but finitely many places, a sample
whose evaluation of T approximates the cold price to within 1. Moreover,
each sample is dominated by cold price on *all* integral tensors. From
these samples we get residue upper prices as in Lift. We take the thermal
parameter
  t := max (w * D) 1 * degree,
for width bound w and format size bound p^D. This way any lift of residue
zero has log cost per entry at most -(t/e) log p (ramification index e),
as negative as required to control the whole tensor. Our conclusion has no
unramified hypothesis and even works for arbitrary residue fields; for
the statement in terms of rational primes see `recovery_of_productFormulaAt`.

Notice t depends on the field degree, so no uniform threshold for
"all sufficiently large primes" as the field varies is asserted (nor
needed). There is no dependence-on-degree in the actual error bounds.
-/

namespace OAI.NumberTheory.ABC.Cost

open NumberField Filter OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis

variable {K X : Type} [Field K] [NumberField K]
variable (H : ColdPrice K) (h : H.ProductFormulaAt (RingHom.id K))

include h in
/-- Cofinitely often, a sample approximates one chosen cold price. -/
lemma eventually_close [Finite X] (L : Layout Plane X) {T : X → K}
    (hi : ∀ x, IsIntegral ℤ (T x)) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ v in cofinite, ∃ P : H.Sample (RingHom.id K) t v,
      H.val L T ≤ P.price.val L T + 1 := by
  rcases eq_or_ne T 0 with rfl | hT
  · exact .of_forall fun v => ⟨(h.sample_nonempty ht v).some, by simp⟩
  -- If there were infinitely many bad places, query ProductFormulaAt at
  -- sufficiently many of them. Each negative contribution is
  -- bounded away from zero; their sum eventually beats t * arch.
  rw [eventually_cofinite]
  by_contra bad
  let δ : ℝ := (Module.finrank ℚ K : ℝ)⁻¹
  have hδ : 0 < δ := inv_pos.mpr (by exact_mod_cast Module.finrank_pos)
  obtain ⟨m, hm⟩ := exists_nat_gt (t * Price.arch T / δ)
  obtain ⟨s, hs, e⟩ := Set.Infinite.exists_subset_card_eq bad m
  obtain ⟨P, hP⟩ := h L hT hi s ht
  refine hP.not_gt (lt_of_le_of_lt
    (add_le_add (Finset.sum_le_sum (g := fun _ => -δ) ?_) le_rfl) ?_)
  · intro v _
    have gap : (P v).price.real L T - H.real L T ≤ -1 := by
      by_contra! hg
      refine hs v.property ⟨P v, ?_⟩
      rw [H.val_eq_real _ hT, (P v).price.val_eq_real _ hT,
        ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_le_coe]
      linarith only [hg]
    refine le_trans (mul_le_mul_of_nonneg_left gap v.val.place.weight_pos.le) ?_
    simpa using neg_le_neg v.val.place.inv_finrank_le_weight
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, e, nsmul_eq_mul]
  linarith only [(div_lt_iff₀ hδ).mp hm]

lemma eventually_unit_entry (T : X → 𝓞 K) :
    ∀ᶠ v : FinPlace K in cofinite,
      algebraMap _ K ∘ T ≠ 0 → ∃ x, T x ∉ v.asIdeal := by
  rcases eq_or_ne (algebraMap _ K ∘ T) 0 with hz | hn
  · simp [hz]
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hn
  filter_upwards [Place.eventually_iff_fin.mp (Place.eventually_one hx)] with v hv _
  exact ⟨x, (v.abv_eq_one_iff _).mp hv⟩

include h in
/-- Upper price recovery for cofinitely many finite places v,
size bound p^D where p is the residue characteristic of v. -/
theorem eventually_recovers [Finite X]
    (L : Layout Plane X) (T : X → 𝓞 K) (w : ℝ) (D : ℕ) :
    ∀ᶠ v : FinPlace K in cofinite, ∀ {F : Type} [Field F] (red : 𝓞 K →+* F),
      RingHom.ker red = v.asIdeal → Function.Surjective red →
      ∃ R : UpperPrice F, R.Recovers w (v.resPrime.val ^ D) H red L T := by
  let t : ℝ := max (w * D) 1 * Module.finrank ℚ K
  have hmax := zero_lt_one.trans_le (le_max_right (w * D) 1)
  have ht : 0 < t := mul_pos hmax (by exact_mod_cast Module.finrank_pos)
  have hi : ∀ x, IsIntegral ℤ ((algebraMap _ K ∘ T) x) := fun x => (T x).property
  filter_upwards [eventually_close H h L hi ht, eventually_unit_entry T]
    with v hP hnz F _ red ker surj
  obtain ⟨P, hP⟩ := hP
  have kernel (x) : red x = 0 ↔ x ∈ v.asIdeal := by rw [← ker]; rfl
  refine Lift.exists_recovers P surj ?_ ?_ ?_ hP
  · intro x hx
    have hv := (v.abv_eq_one_iff x).mpr ((kernel x).not.mp hx)
    change P.av ((RingHom.id K) (x : K)) = 1
    rw [P.av_map, hv, Real.one_rpow]
  · intro x hx
    refine log_av_le H P ht ?_ x ((kernel x).mp hx)
    have he : v.e ≤ Module.finrank ℚ K :=
      (Nat.le_mul_of_pos_right _ v.f_pos).trans v.place.deg_le_finrank
    exact mul_le_mul (le_max_left ..) (by exact_mod_cast he) (by positivity) hmax.le
  · intro hz
    obtain ⟨x, hx⟩ := hnz hz
    exact Function.ne_iff.mpr ⟨x, (kernel _).not.mpr hx⟩

include h in
/-- Residue upper price recovery follows from finite price comparison
at the identity on K. -/
theorem recovery_of_productFormulaAt : Recovery H := by
  intro X _ L T w D
  have hcoe := (eventually_recovers H h L T w D).filter_mono
    (comap_cofinite_le fun v => v.resPrime.val)
  rw [← Nat.cofinite_eq_atTop]
  filter_upwards [eventually_comap.mp hcoe] with p hp _ red
  have prime : p.Prime := Fact.out
  have pmem : (p : 𝓞 K) ∈ RingHom.ker red := by simp
  have nb : RingHom.ker red ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at pmem
    exact prime.ne_zero (by exact_mod_cast pmem)
  let v : FinPlace K := ⟨_, RingHom.ker_isPrime red, nb⟩
  have res := (v.prime_mem_iff _ prime).mp pmem
  simpa only [res] using hp v res red rfl (ZMod.ringHom_surjective red)

end OAI.NumberTheory.ABC.Cost
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Gauge_NFLaws
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gauges and determinants over number fields: basics

* Height comparisons (also general systems).
* `Laws` for `Place K`.
* Gauges good off a finite set.
* Computing determinant norms via tests in the completion.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-! ## The mean -/

open Filter

variable [NumberField K]

theorem light_iff_eventually {f : Place K → ℝ} :
    Light f ↔ ∀ᶠ v in cofinite, f v = 0 := Iff.rfl

theorem Light.hasFiniteSupport {f : Place K → ℝ} (hf : Light f) :
    Function.HasFiniteSupport f := hf

theorem Light.hasSum {f : Place K → ℝ} (hf : Light f) :
    HasSum (fun v => v.weight * f v) (mean f) :=
  hasSum_finsum (hf.hasFiniteSupport.mul_right _)

instance instLawsPlace : Laws (Place K) where
  light_arch c := Place.finite_isInf.subset fun v hv =>
    of_not_not fun h => hv (arch_eq_zero h c)
  light_log x := Place.hasFiniteSupport_log x
  light_of_le {f g} hg h := light_iff_eventually.mpr
    ((light_iff_eventually.mp hg).mono fun v hv =>
      abs_nonpos_iff.mp ((h v).trans_eq (by rw [hv, abs_zero])))
  light_add hf hg := hf.hasFiniteSupport.add hg.hasFiniteSupport
  light_mul c {_} hf := hf.hasFiniteSupport.mul_right (fun _ => c)
  mean_arch c := by
    rw [mean_place]
    refine Eq.trans ?_ ((congrArg (· * c) (Place.sum_weight_base K none)).trans (one_mul _))
    rw [finsum_mul]
    apply finsum_congr
    intro v
    by_cases h : v.base = none
    · rw [ite_eq_left h, arch_eq h]
    · rw [ite_eq_right h, arch_eq_zero h, mul_zero, zero_mul]
  product_formula := Place.product_formula
  mean_mono hf hg h := hasSum_le
    (fun v => mul_le_mul_of_nonneg_left (h v) v.weight_pos.le) hf.hasSum hg.hasSum
  mean_add hf hg := by
    simp only [mean_place, mul_add]
    exact finsum_add_distrib (hf.hasFiniteSupport.mul_right _) (hg.hasFiniteSupport.mul_right _)
  mean_mul c {_} _ := by
    rw [mean_place, mean_place, mul_finsum]
    exact finsum_congr fun _ => mul_left_comm ..

theorem Light.eventually {f : Place K → ℝ} (hf : Light f) :
    ∀ᶠ v in cofinite, f v = 0 := hf

/-! ## The `Good` predicate via agreement at almost all places -/

/-! ## Tests in the completion -/

/-! ## Existence of rounding budgets -/

universe u

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Place_Approx
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_deg _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_weight
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Approximation, fractional ideals and completions

* Weak and strong (all finite places) approximation.
* Finite-place value groups in the completions.
* Fractional ideals via their box radii: membership, factorization,
  absolute norm.
* Maps on completions and relative degrees.
-/

section
noncomputable section


open NumberField Function Filter
open IsDedekindDomain
open scoped Classical nonZeroDivisors

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

/-! ### Fractional ideals and radii -/

open FractionalIdeal

variable {I J : FracIdeal K}

namespace FinPlace

variable (v : FinPlace K)

lemma radius_pos (hI : I ≠ 0) : 0 < v.radius I := by
  rw [radius_eq v hI]
  exact zpow_pos v.step_pos _

lemma radius_nonneg (I : FracIdeal K) : 0 ≤ v.radius I := by
  rcases eq_or_ne I 0 with rfl | h
  · simp
  exact (v.radius_pos h).le

lemma radius_mono : Monotone v.radius := by
  intro I J h
  rcases eq_or_ne I 0 with rfl | hI
  · rw [map_zero]
    exact v.radius_nonneg J
  have hJ : J ≠ 0 := by
    rintro rfl
    exact hI (h.antisymm I.zero_le)
  rw [radius_eq v hI, radius_eq v hJ, zpow_le_zpow_iff_right₀ v.one_lt_step, neg_le_neg_iff]
  exact count_mono K v hI h

lemma eventually_radius (hI : I ≠ 0) :
    ∀ᶠ v : FinPlace K in cofinite, v.radius I = 1 := by
  filter_upwards [finite_factors I] with v hv
  rw [radius_eq _ hI, hv, neg_zero, zpow_zero]

lemma abv_le_radius {x : K} (hx : x ∈ I) : v.abv x ≤ v.radius I := by
  rw [← radius_span]
  exact v.radius_mono (spanSingleton_le_iff_mem.mpr hx)

lemma le_iff_radius_le : I ≤ J ↔ ∀ v : FinPlace K, v.radius I ≤ v.radius J := by
  refine ⟨fun h v => v.radius_mono h, fun h => ?_⟩
  rcases eq_or_ne I 0 with rfl | hI
  · exact J.zero_le
  have hJ : J ≠ 0 := by
    rintro rfl
    let w : FinPlace K := (Classical.ofNonempty : PPlace K 2).val
    exact (w.radius_pos hI).not_ge (by simpa using h w)
  suffices hle : I * J⁻¹ ≤ 1 by
    simpa [mul_assoc, inv_mul_cancel₀ hJ] using mul_le_mul_of_nonneg_right hle J.zero_le
  intro x hx
  have hi : IsIntegral ℤ x := (isIntegral_iff x).mpr (fun v => (v.abv_le_radius hx).trans (by
    rw [map_mul, map_inv₀, ← div_eq_mul_inv, div_le_one (v.radius_pos hJ)]
    exact h v))
  exact (mem_one_iff _).mpr ⟨⟨x,hi⟩,rfl⟩

lemma mem_iff_le_radius {x : K} : x ∈ I ↔ ∀ v : FinPlace K, v.abv x ≤ v.radius I := by
  rw [← spanSingleton_le_iff_mem, le_iff_radius_le]
  simp

lemma absNorm_eq_finprod (hI : I ≠ 0) :
    (absNorm I : ℝ) = ∏ᶠ w : FinPlace K, (w.radius I)⁻¹ ^ w.deg := by
  let f (w : FinPlace K) := (w.asIdeal : FracIdeal K) ^ count K w I
  have hf : HasFiniteMulSupport f := by
    apply (eventually_cofinite (p := fun w => f w = 1)).mp
    filter_upwards [finite_factors I] with w hw
    simp [f,hw]
  have h : ∏ᶠ w, f w = I := finprod_heightOneSpectrum_factorization' K hI
  let g : FracIdeal K →*₀ ℝ := (Rat.castHom ℝ).toMonoidWithZeroHom.comp absNorm
  change g I = _
  conv => lhs; rw [← h, map_finprod g hf]
  refine finprod_congr fun w => ?_
  change (absNorm ((w.asIdeal : FracIdeal K) ^ count K w I) : ℝ) = _
  rw [map_zpow₀, coeIdeal_absNorm, Rat.cast_zpow, Rat.cast_natCast, ← w.step_pow_deg,
    radius_eq w hI, zpow_neg, inv_inv, ← zpow_natCast, ← zpow_mul, mul_comm _ (count ..),
    zpow_mul, zpow_natCast]

lemma log_absNorm (hI : I ≠ 0) :
    Real.log (absNorm I) = ∑ᶠ w : FinPlace K, -(w.deg * Real.log (w.radius I)) := by
  rw [absNorm_eq_finprod hI,
    Real.log_finprod (fun w => pow_pos (inv_pos.mpr (w.radius_pos hI)) _)]
  exact finsum_congr (fun _ => by rw [Real.log_pow, Real.log_inv, mul_neg])

lemma le_floorLog_iff (r : ℝ) (n : ℤ) :
    n ≤ v.floorLog r ↔ v.step ^ n ≤ Real.exp r := by
  rw [floorLog, Int.le_floor, le_div_iff₀ (Real.log_pos v.one_lt_step),
    ← Real.log_le_iff_le_exp (zpow_pos v.step_pos _), Real.log_zpow]

lemma step_floorLog_le (r : ℝ) : v.step ^ (v.floorLog r) ≤ Real.exp r :=
  (v.le_floorLog_iff ..).mp le_rfl

lemma le_step_floorLog_iff (r : ℝ) (x : K) :
    v.abv x ≤ v.step ^ (v.floorLog r) ↔ v.abv x ≤ Real.exp r := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.exp_nonneg, (zpow_pos v.step_pos (v.floorLog r)).le]
  rw [v.abv_eq_step hx, zpow_le_zpow_iff_right₀ v.one_lt_step, le_floorLog_iff]

lemma step_floorLog_eq {r : ℝ} (h : ∃ x, v.abv x = Real.exp r) :
    v.step ^ (v.floorLog r) = Real.exp r := by
  obtain ⟨x,hx⟩ := h
  exact (v.step_floorLog_le r).antisymm (hx.ge.trans ((v.le_step_floorLog_iff r x).mpr hx.le))

/-- Fractional ideal of a box. The input should have finite support. -/
def idealOfBox (R : FinPlace K → ℝ) : FracIdeal K :=
  ∏ᶠ w : FinPlace K, (w.asIdeal : FracIdeal K) ^ (- w.floorLog (R w))

lemma idealOfBox_ne_zero (R : FinPlace K → ℝ) : idealOfBox R ≠ 0 :=
  finprod_ne_zero (fun w => zpow_ne_zero _ (coeIdeal_ne_zero.mpr w.ne_bot))

variable {R : FinPlace K → ℝ}

lemma count_idealOfBox (hR : HasFiniteSupport R) :
    count K v (idealOfBox R) = - v.floorLog (R v) := by
  refine count_finprod K v (fun w : FinPlace K => - w.floorLog (R w)) ?_
  have h : ∀ᶠ w in cofinite, R w = 0 := eventually_cofinite.mpr hR
  filter_upwards [h] with w hw using (by rw [hw, floorLog_zero, neg_zero])

lemma radius_idealOfBox (hR : HasFiniteSupport R) :
    v.radius (idealOfBox R) = v.step ^ v.floorLog (R v) := by
  rw [radius_eq v (idealOfBox_ne_zero R), count_idealOfBox v hR, neg_neg]

lemma mem_idealOfBox (hR : HasFiniteSupport R) (x : K) :
    x ∈ idealOfBox R ↔ ∀ v : FinPlace K, v.abv x ≤ Real.exp (R v) := by
  simp_rw [mem_iff_le_radius, radius_idealOfBox _ hR, le_step_floorLog_iff]

lemma exists_fracIdeal (hR : HasFiniteSupport R)
    (hex : ∀ w : FinPlace K, ∃ x, w.abv x = Real.exp (R w)) :
    ∃ I : (FracIdeal K)ˣ,
      (∀ x ∈ I.val, ∀ w : FinPlace K, w.abv x ≤ Real.exp (R w)) ∧
      Real.log (absNorm I.val) = ∑ᶠ w : FinPlace K, -(w.deg * R w) := by
  refine ⟨Units.mk0 (idealOfBox R) (idealOfBox_ne_zero R), fun x => (mem_idealOfBox hR x).mp, ?_⟩
  change Real.log (absNorm (idealOfBox R)) = _
  rw [log_absNorm (idealOfBox_ne_zero R)]
  refine finsum_congr fun w => ?_
  rw [radius_idealOfBox w hR, w.step_floorLog_eq (hex w), Real.log_exp]

end FinPlace

/-! ### Maps on completions -/

variable {L M : Type*} [Field L] [NumberField L] [Field M] [NumberField M]

namespace PPlace

variable {p : ℕ}
variable {u : PPlace M p} {v : PPlace K p} {w : PPlace L p}

lemma place_injective : Injective (place (K := K) (p := p)) :=
  fun _ _ h => Subtype.ext (Place.fin.inj h)

lemma comap_eq_iff (i : K →+* L) :
    w.comap i = v ↔ w.place.comap i = v.place :=
  place_injective.eq_iff.symm

@[simp] lemma comap_id (v : PPlace K p) : v.comap (RingHom.id K) = v :=
  (comap_eq_iff _).mpr v.place.comap_id

lemma comap_symm_eq (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    v.comap e.symm.toRingHom = w :=
  (comap_eq_iff _).mpr (Place.comap_symm_eq e ((comap_eq_iff _).mp h))

variable [Fact p.Prime]

def map (i : K →+* L) (h : w.comap i = v) :
    v.place.Completion →ₐ[ℚ_[p]] w.place.Completion where
  __ := Place.map i ((comap_eq_iff i).mp h)
  commutes' := Place.map_commutes_of_dense (Padic.denseRange_ratCast p) _ _

@[simp] lemma map_algebraMap (i : K →+* L) (h : w.comap i = v) (x : K) :
    map i h (algebraMap K _ x) = algebraMap L _ (i x) :=
  Place.map_algebraMap i ((comap_eq_iff i).mp h) x

@[simp] lemma norm_map (i : K →+* L) (h : w.comap i = v) (x) : ‖map i h x‖ = ‖x‖ :=
  Place.norm_map i ((comap_eq_iff i).mp h) x

end PPlace

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Gauge_Minkowski
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Minkowski bounds over a number field

We work directly over the field (the target centers in the field itself).
A log-radius will be assumed exact at finite places, not falling strictly
between two values. The homogeneous problem is Minkowski's theorem on a
convex body in a fractional ideal. Multiplying one such small element by
a bounded basis gives the inhomogeneous and counting versions.

For an adelic gauge, we deduce the following (the assembly node `MinkowskiLaws`):
* A representative of each line with good control at every place, and discreteness
  of costs.
* Asymptotic lower bound for counts in terms of the cost: induct by quotienting
  by a line. This uses inhomogeneous scalar counting in fibers. It avoids any
  calculation of a high-rank adelic volume.
* Upper bound by successive minima by parity splitting (as in real GoN).
* Lower bound by successive minima by combining independent vectors.
* Sum of minima estimate by comparing the asymptotic counts.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical

open Filter NumberField

variable {K : Type*} [Field K] [NumberField K]

theorem finrank_mul_mean {R : Place K → ℝ} (hR : Light R) :
    finrank ℚ K * mean R = (∑ w : InfinitePlace K, w.mult * R (.inf w)) +
      ∑ᶠ w : FinPlace K, w.deg * R (.fin w) := by
  have : finrank ℚ K * mean R = ∑ᶠ v : Place K, v.deg * R v := by
    rw [mean_place, mul_finsum]
    refine finsum_congr fun v => ?_
    rw [Place.weight, ← mul_assoc, mul_div_cancel₀ _ finrank_pos.ne']
  exact this.trans (Place.finsum_split (hR.hasFiniteSupport.mul_right _))

open mixedEmbedding _root_.MeasureTheory
open scoped NNReal ENNReal

theorem minkowskiBound_le (I : (FracIdeal K)ˣ) :
    (minkowskiBound K I).toReal ≤
      exp (log (FractionalIdeal.absNorm I.val) +
        |log (discr K)| + finrank ℚ K) := by
  rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_latticeBasis]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, ENNReal.coe_toReal, Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
  rw [ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg _)),
    exp_add, exp_add, mixedEmbedding.finrank]
  refine mul_le_mul (mul_le_mul (le_exp_log _) ?_ (by positivity) (by positivity))
    ?_ (by positivity) (by positivity)
  · refine (mul_le_of_le_one_left (sqrt_nonneg _)
      (pow_le_one₀ (by norm_num) (by norm_num))).trans ?_
    refine (le_exp_log _).trans (exp_le_exp.mpr ?_)
    rw [log_sqrt (abs_nonneg _), log_abs]
    linarith [le_abs_self (log (discr K)), abs_nonneg (log (discr K))]
  · rw [← mul_one (finrank ℚ K : ℝ), exp_nat_mul]
    exact pow_le_pow_left₀ zero_le_two (by linarith [add_one_le_exp (1:ℝ)]) _

theorem exists_small_scalar {R : Place K → ℝ} (hR : Light R)
    (hf : ∀ v : Place K, ¬ v.IsInf → ∃ a : K, v.abv a = exp (R v))
    (hm : |log (discr K)| / finrank ℚ K + 1 < mean R) :
    ∃ a : K, a ≠ 0 ∧ ∀ v, v.abv a ≤ exp (R v) := by
  obtain ⟨I, hI, hlog⟩ := FinPlace.exists_fracIdeal (R := fun v => R (.fin v))
    (Place.eventually_iff_fin.mp hR.eventually)
    (fun v => hf (.fin v) (by simp))
  have h : (minkowskiBound K I).toReal <
      (volume (convexBodyLT K fun w => (exp (R (.inf w))).toNNReal)).toReal := by
    refine lt_of_lt_of_le ?_ (exp_le_volume (fun w => R (.inf w)))
    refine (minkowskiBound_le I).trans_lt (exp_lt_exp.mpr ?_)
    rw [hlog, finsum_neg_distrib]
    have hpos := finrank_pos (K := K)
    linear_combination ↑(finrank ℚ K) * hm + finrank_mul_mean hR -
      mul_div_cancel₀ |log (discr K)| hpos.ne'
  obtain ⟨x, hx, hx0, hx'⟩ := exists_ne_zero_mem_ideal_lt K I
    (lt_of_not_ge (fun he => h.not_ge (ENNReal.toReal_mono (minkowskiBound_lt_top K I).ne he)))
  refine ⟨x, hx0, ?_⟩
  rintro (w | w)
  · exact le_trans (hx' w).le (Real.coe_toNNReal _ (exp_pos _).le).le
  · exact hI x hx w

/-! ## Finiteness -/

/-! ## Many scalar multiples -/

/-! ## Counting in fibers -/

/-! ## Asymptotic lower count -/

/-! ## Parity upper bound -/

/-! ## Counting for all radii -/

/-! ## Sum of minima -/

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Place_Budget
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Height budgets and denominators in number fields

* `Place.logHeight_eq`: rewrite Mathlib's logarithmic height per degree as
  a sum with the absolute weights.
* `Place.exists_denominator'`: simultaneous archimedean and denominator
  bounds for a tuple.
-/

section
noncomputable section


open NumberField Function Filter
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

namespace Place

variable (v : Place K) {x : ι → K}

lemma log_abvMax_le_logHeight (hx : (Set.range x).Finite)
    (h : ∀ w : Place K, 1 ≤ w.abvMax x) :
    Real.log (v.abvMax x) ≤ Height.logHeight x := by
  rw [logHeight_eq_finsum hx]
  have h' (w : Place K) := Real.log_nonneg (h w)
  refine le_trans ?_ (single_le_finsum v
    ((hasFiniteSupport_log_abvMax hx).mul_right fun w => (w.deg : ℝ))
    (fun w => mul_nonneg (by positivity) (h' w)))
  exact le_mul_of_one_le_left (h' v) (by exact_mod_cast v.deg_pos)

lemma abvMax_le_exp_logHeight (hx : (Set.range x).Finite)
    (h : ∀ w : Place K, 1 ≤ w.abvMax x) :
    v.abvMax x ≤ Real.exp (Height.logHeight x) :=
  (Real.log_le_iff_le_exp (zero_lt_one.trans_le (h v))).mp
    (v.log_abvMax_le_logHeight hx h)

lemma one_le_abvMax_elim (hx : (Set.range x).Finite) :
    1 ≤ v.abvMax fun o => Option.elim o 1 x := by
  simpa using v.le_abvMax (finite_range_elim hx 1) none

lemma abv_le_exp_logHeight (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ Real.exp (Height.logHeight fun o => Option.elim o 1 x) :=
  (v.le_abvMax (finite_range_elim hx 1) (some i)).trans
    (v.abvMax_le_exp_logHeight (finite_range_elim hx 1) (fun w => w.one_le_abvMax_elim hx))

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ844VE.ExtendedRiemannHypothesis_Price_Height_Arithmetic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic tools for the height obstruction

* `rescale`: make a tensor integral while respecting given constraints
  on the absolute value of the scaling factor at each infinite place,
  as long as we have room in the mean. Application of Minkowski.
* `glue`: given local approximations to a fixed tensor, produce a
  simultaneous approximation as a linear combination of those. CRT.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

open Real Filter NumberField
open OAI.NumberTheory.Transcendence.Arith Gauge

variable {K X : Type} [Field K] [NumberField K] [Finite X]

/-- If the weighted sum of prescribed rates is sufficiently negative
and our tensor has finite absolute values within the prescribed bounds,
a scaling factor can simultaneously make it integral and meet the
archimedean constraints. -/
theorem rescale {U : X → K} (hU : U ≠ 0)
    {r : Place K → ℝ} {μ : ℝ} (hr : HasMean r μ) (hμ : μ < -cost K)
    (hu : ∀ (v : FinPlace K) (x : X), v.abv (U x) ≤ exp (r (.fin v))) :
    ∃ c : K, c ≠ 0 ∧ (∀ x, IsIntegral ℤ ((c • U) x)) ∧
      ∀ w : InfinitePlace K, w c ≤ exp (-r (.inf w)) := by
  classical
  -- Adjust rates down to exact values at finite places.
  let R (v : Place K) := if v.IsInf then r v else log (v.abvMax U)
  have hR : Light R := by
    rw [light_iff_eventually, Place.eventually_iff_fin]
    filter_upwards [Place.eventually_iff_fin.mp
      (Place.eventually_abvMax (Set.finite_range _) hU)] with v hv
    simp [R, hv]
  have pos (v : Place K) := v.abvMax_pos (Set.finite_range _) hU
  have hRle : mean R ≤ μ := hR.hasMean.le hr (by
    rintro (w | v)
    · simp [R]
    · simp only [R, Place.not_isInf_fin, ↓reduceIte]
      exact (log_le_iff_le_exp (pos _)).mpr (Place.abvMax_le _ (exp_pos _).le (hu v)))
  have hm : cost K < mean (fun v => -R v) := by rw [mean_neg hR]; linarith
  have hexp (v : Place K) (hv : ¬ v.IsInf) :
      exp (-R v) = (v.abvMax U)⁻¹ := by rw [exp_neg]; simp [R, hv, exp_log (pos v)]
  have hexact (v : Place K) (hv : ¬ v.IsInf) : ∃ a, v.abv a = exp (-R v) := by
    have : Nonempty X := (Function.ne_iff.mp hU).nonempty
    obtain ⟨x, hx⟩ := v.exists_eq_abvMax (Set.finite_range U)
    exact ⟨(U x)⁻¹, by rw [map_inv₀, hx, hexp v hv]⟩
  obtain ⟨c, hc, h⟩ := exists_small_scalar hR.neg hexact hm
  refine ⟨c, hc, fun x => ?_, fun w => by
    simpa [R, InfinitePlace.coe_apply] using h (.inf w)⟩
  rw [FinPlace.isIntegral_iff]
  intro v
  rw [Pi.smul_apply, smul_eq_mul, map_mul]
  have hv := h (.fin v)
  rw [hexp _ (by simp)] at hv
  exact (mul_le_mul hv (Place.le_abvMax _ (Set.finite_range U) x)
    (v.abv.nonneg _) (inv_nonneg.mpr (pos _).le)).trans (inv_mul_cancel₀ (pos _).ne').le

/-- Ultrametric inequality for finite places, in exponential form. -/
lemma abv_sum_le (v : FinPlace K) {ι : Type} {s : Finset ι} {f : ι → K} {r : ℝ}
    (h : ∀ i ∈ s, v.abv (f i) ≤ exp r) : v.abv (∑ i ∈ s, f i) ≤ exp r := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using (exp_pos r).le
  · obtain ⟨i, hi, h'⟩ := v.isNonarchimedean.finset_image_add_of_nonempty f hs
    exact h'.trans (h i hi)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end
end
end

section
-- module Solutions.OAIQ844VE.ExtendedRiemannHypothesis_Price_Height_Amp
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Amplifying a two-term expansion

Suppose our tensor is `E + Z` where `E` is small and `Z` cheap.
Split its `n`th power according to the number of factors Z:
the low part remains small, the high part remains cheap.

Binary expansion with price and local size estimates: compare
`OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Expansion`.
We use natural logarithms, consider all finite places and split by a threshold.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

open OAI.NumberTheory.Transcendence Tensor Arith
open NumberField Real

variable {K X : Type} [Field K] {n : ℕ}

variable {E Z : X → K} {a d : ℝ}

/-- The size penalty `d` from Z affects only the small fraction
`θ`. No cost to sum words at a finite place. -/
lemma fin_low [NumberField K] (n : ℕ) (θ : ℝ) (v : FinPlace K) (hd : 0 ≤ d)
    (hE : ∀ x, v.abv (E x) ≤ exp a)
    (hZ : ∀ x, v.abv (Z x) ≤ exp (a + d)) (x) :
    v.abv (low E Z n θ x) ≤ exp (n * (a + θ * d)) := by
  rw [low, part, Finset.sum_apply]
  refine abv_sum_le v (fun f _ => ?_)
  split
  · rename_i hf
    refine le_trans ?_ (exp_le_exp.mpr (cost_low hf hd))
    rw [← sum_letters, exp_sum, tpi_apply, map_prod]
    refine Finset.prod_le_prod (fun _ _ => v.abv.nonneg _) (fun i _ => ?_)
    cases f i
    · exact hE _
    · exact hZ _
  · simpa using (exp_pos _).le

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_HeightPrice_Offers
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.ABC.HeightPrice

open Real NumberField
open OAI.NumberTheory.Transcendence Tensor Arith Gauge
open OAI.NumberTheory.ExtendedRiemannHypothesis Price Price.Height

variable {K X : Type} [Field K] [NumberField K]

@[expose] def Bound (v : Place K) (T : X → K) (a : ℝ) : Prop :=
  match v with
  | .inf w => archEu w T ≤ exp a
  | .fin w => ∀ x, w.abv (T x) ≤ exp a

variable {v : Place K} {T U : X → K} {a b : ℝ}

theorem Bound.mono (h : Bound v T a) (hle : a ≤ b) : Bound v T b := by
  have he := exp_le_exp.mpr hle
  cases v with
  | inf => exact le_trans h he
  | fin => exact fun x => (h x).trans he

theorem ga_inf (w : InfinitePlace K) (c : ℝ) : Gauge.arch (.inf w : Place K) c = c :=
  arch_eq (Place.isInf_inf w) c

theorem ga_fin (w : FinPlace K) (c : ℝ) : Gauge.arch (.fin w : Place K) c = 0 :=
  arch_eq_zero (Place.not_isInf_fin w) c

theorem Bound.neg (h : Bound v T a) : Bound v (-T) a := by
  cases v <;> simpa [Bound] using h

variable [Finite X]

theorem Bound.add (h : Bound v T a) (h' : Bound v U a) :
    Bound v (T + U) (a + Gauge.arch v 1) := by
  cases v with
  | fin v =>
    rw [ga_fin, add_zero]
    exact fun x => (v.isNonarchimedean ..).trans (max_le (h x) (h' x))
  | inf w =>
    have hh : archEu w (T + U) ≤ archEu w T + archEu w U := by
      simpa [add_comm] using archEu_sum_le w Finset.univ (fun b : Bool => cond b T U)
    rw [ga_inf]
    refine hh.trans ((add_le_add h h').trans ?_)
    rw [exp_add, ← mul_two]
    gcongr
    exact (one_add_one_eq_two.symm.le.trans (add_one_le_exp _))

theorem Bound.smul (h : Bound v T a) {c : K} (hc : v.abv c ≤ exp b) :
    Bound v (c • T) (b + a) := by
  cases v with
  | fin v =>
    intro x
    rw [Pi.smul_apply, smul_eq_mul, map_mul, exp_add]
    exact mul_le_mul hc (h x) (v.abv.nonneg _) (exp_pos _).le
  | inf w =>
    simp only [Bound, archEu_smul, exp_add]
    exact mul_le_mul hc h (archEu_nonneg ..) (exp_pos _).le

theorem Bound.pow (h : Bound v T a) (n : ℕ) :
    Bound v (tpow T n) (n * a) := by
  cases v with
  | fin v =>
    intro x
    rw [tpow_apply, map_prod]
    calc
      _ ≤ ∏ _ : Fin n, exp a :=
        Finset.prod_le_prod (fun _ _ => v.abv.nonneg _) (fun _ _ => h _)
      _ = _ := by simp [exp_nat_mul]
  | inf w =>
    simp only [Bound, archEu_tpow, exp_nat_mul]
    exact pow_le_pow_left₀ (archEu_nonneg ..) h _

omit [Finite X] in
/-- Existence of some bound at infinity, uniformly over the (finitely
many) infinite places, with given offset at each. -/
theorem bound_inf (T : X → K) (r : InfinitePlace K → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w, Bound (.inf w) T (r w + C) := by
  obtain ⟨c, hc⟩ := (Set.finite_range fun w => archEu w T - r w).bddAbove
  refine ⟨max c 0, le_max_right .., fun w => le_trans ?_ (add_one_le_exp _)⟩
  linarith only [hc (Set.mem_range_self w), le_max_left c 0]

variable {H : ColdPrice K} {s : Finset Plane} {L : Layout Plane X}
variable {h g θ : ℝ}

/-- New rate for the remainder outside the cut. Two nats per factor at infinity
cover summation and the potential factor two when deducing an upper bound for U. -/
@[expose] noncomputable def blend (v : Place K) (θ a b : ℝ) : ℝ :=
  (1 - θ) * a + θ * b + Gauge.arch v 2

theorem cut_bound (hE : Bound v (T - U) a) (hT : Bound v T b)
    (hab : a ≤ b) (hθ : θ ≤ 1) (n : ℕ) :
    Bound v (tpow T n - cut T U n θ) (n * blend v θ a b) := by
  have hU : Bound v U (a + (b - a + Gauge.arch v 1)) := by
    rw [show a + _ = b + Gauge.arch v 1 by ring]
    simpa using hT.add (hE.neg.mono hab)
  have he := tpow_split (T - U) U n θ
  rw [sub_add_cancel] at he
  rw [he, cut, add_sub_cancel_right]
  cases v with
  | fin v =>
    rw [ga_fin, add_zero] at hU
    rw [blend, ga_fin, add_zero, show (1 - θ) * a + θ * b = a + θ * (b - a) by ring]
    exact fin_low n θ v (sub_nonneg.mpr hab) hE hU
  | inf w =>
    rw [ga_inf] at hU
    rw [blend, ga_inf]
    refine (arch_low n θ w (by linarith only [hab] : 0 ≤ b - a + 1) hE hU).trans ?_
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    linarith only [hθ, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

end OAI.NumberTheory.ABC.HeightPrice
end
end

section
-- module Solutions.OAIQ844VE.ABC_HeightPrice_Patched
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.ABC.HeightPrice

open Real NumberField
open OAI.NumberTheory.Transcendence Tensor Arith Gauge
open OAI.NumberTheory.ExtendedRiemannHypothesis Price Price.Height

variable {K X : Type} [Field K] [NumberField K]

variable [Finite X]

/-- T has price h, and cheaper tensors F and A save g.
At finite places subtract F, at infinity subtract A; the result
obeys the norm bounds. -/
structure Patched (H : ColdPrice K) (L : Layout Plane X)
    (T : X → K) (h g : ℝ) (a : Place K → ℝ) (F A : X → K) : Prop where
  fee : H.val L T = ↑h
  fcheap : H.val L F ≤ ↑(h - g)
  acheap : H.val L A ≤ ↑(h - g)
  fin (v : FinPlace K) : Bound (.fin v) (T - F) (a (.fin v))
  inf (w : InfinitePlace K) : Bound (.inf w) (T - A) (a (.inf w))

variable {H : ColdPrice K} {s : Finset Plane} {L : Layout Plane X} {T F A : X → K}
  {h g θ μ : ℝ} {a b : Place K → ℝ}

theorem Patched.amplify (p : Patched H L T h g a F A)
    (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hθ : θ ∈ Set.Ioo 0 1) (hg : 2 * toll s + 1 ≤ θ * g)
    (hb : ∀ v, Bound v T (b v)) (hab : ∀ v, a v ≤ b v) (n : ℕ) :
    Patched H (L.pow n) (tpow T n) (n * h) n
      (fun v => n * blend v θ (a v) (b v)) (cut T F n θ) (cut T A n θ) where
  fee := fee_pow p.fee n
  fcheap := cut_fee hs hL p.fee.le p.fcheap hθ.1 hg n
  acheap := cut_fee hs hL p.fee.le p.acheap hθ.1 hg n
  fin v := cut_bound (p.fin v) (hb _) (hab _) hθ.2.le n
  inf w := cut_bound (p.inf w) (hb _) (hab _) hθ.2.le n

theorem Patched.endgame (p : Patched H L T h g a F A) (ho : ArchOnly H)
    (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hθ : θ ∈ Set.Ioo 0 1) (hg : 2 * toll s + 1 ≤ θ * (g - 2 * toll s))
    {D : ℝ} (hD : 0 ≤ D)
    (hover : ∀ w, Bound (.inf w) (T - F) (a (.inf w) + D))
    (ha : HasMean a μ)
    (hμ : μ + (θ * D + 3) < -Price.Height.cost K) : False := by
  have ht : toll s < g := by
    have h0 := toll_nonneg H hs
    have := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hg) hθ.1.le
    linarith only [this, h0]
  have hl := fee_lower hs hL p.fee p.fcheap ht
  have hnz : T - F ≠ 0 := fun he => by simp [he] at hl
  -- Integral rescaling with slack at infinity.
  let extra := θ * D + 3
  obtain ⟨c, hc, hi, hw⟩ := rescale hnz (ha.add (hasMean_arch extra)) hμ (by
    intro v x
    rw [ga_fin, add_zero]
    exact p.fin v x)
  let U := c • (T - F)
  let Y := c • (A - F)
  have hu : U ≠ 0 := smul_ne_zero hc hnz
  have hu' : h - toll s ≤ H.real L U := by
    apply WithBot.coe_le_coe.mp
    rw [← H.val_eq_real L hu, show U = c • (T - F) from rfl, fee_smul H L hc]
    exact hl
  have hy : H.val L Y ≤ ↑(H.real L U - (g - 2 * toll s)) := by
    rw [show Y = c • (A - F) from rfl, fee_smul H L hc]
    exact (fee_sub hs hL p.acheap p.fcheap).trans (WithBot.coe_le_coe.mpr (by linarith only [hu']))
  apply ho L hu hi
  intro n
  refine ⟨tpow U n - cut U Y n θ, cut U Y n θ, (sub_add_cancel ..).symm, fun w => ?_, ?_⟩
  · have hc' : (Place.inf w).abv c ≤ exp (-(a (.inf w) + extra)) := by
      simpa only [ga_inf, Place.abv_inf, InfinitePlace.coe_apply] using hw w
    have hU : Bound (.inf w) U (D - extra) :=
      ((hover w).smul hc').mono (by linarith only)
    have hE : Bound (.inf w) (U - Y) (-extra) := by
      rw [show U - Y = c • (T - A) by
        unfold U Y
        rw [← smul_sub, sub_sub_sub_cancel_right]]
      exact ((p.inf w).smul hc').mono (by linarith only)
    exact (cut_bound hE hU (by linarith only [hD]) hθ.2.le n).mono
      (le_of_eq (by rw [blend, ga_inf]; dsimp only [extra] <;> ring))
  · rw [mul_sub, mul_one]
    exact cut_fee hs hL (H.val_eq_real L hu).le hy hθ.1 hg n

open Filter Topology

/-- Impossible to have a large enough gap *and* maintain negative mean
after amplifying. No assumption on the archimedean growth of F. -/
theorem Patched.obstruction (p : Patched H L T h g a F A) (ho : ArchOnly H)
    (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hθ : θ ∈ Set.Ioo 0 1) (hg : 2 * toll s + 1 ≤ θ * g)
    (hb : ∀ v, Bound v T (b v)) (hab : ∀ v, a v ≤ b v)
    (ha : HasMean (fun v => blend v θ (a v) (b v)) μ) (hμ : μ < 0) : False := by
  obtain ⟨D, hD, hF⟩ := bound_inf (T - F) (fun w => a (.inf w))
  obtain ⟨θ', hθ', hμ'⟩ := small hμ D
  obtain ⟨n, hn, hg'⟩ := ((large (neg_pos.mpr hμ') (Price.Height.cost K + 3)).and
    (large hθ'.1 (2 * toll s + 1 + θ' * (2 * toll s)))).exists
  refine (p.amplify hs hL hθ hg hb hab n).endgame ho hs ((L.supp_pow n).trans hL)
    hθ' (by linarith only [hg']) (mul_nonneg (Nat.cast_nonneg n) hD)
    (fun w => ?_) (ha.const_mul n) (by linarith only [hn])
  -- F's size overhead D has become n*D.
  exact (cut_bound (hF w) ((hb _).mono (le_add_of_nonneg_right hD))
    (by gcongr; exact hab _) hθ.2.le n).mono (le_of_eq (by unfold blend; ring))

end OAI.NumberTheory.ABC.HeightPrice
end

section
-- module Solutions.OAIQ844VE.ABC_HeightPrice_Glue
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.ABC.HeightPrice

open Real NumberField
open OAI.NumberTheory.Transcendence Tensor Arith Gauge
open OAI.NumberTheory.ExtendedRiemannHypothesis Price Price.Height

variable {K X : Type} [Field K] [NumberField K]

variable [Finite X] {T : X → K}

variable {s : Finset Plane} {H : ColdPrice K} {L : Layout Plane X}

noncomputable def overhead (s : Finset Plane) (S : Finset (FinPlace K)) : ℝ :=
  max (Flat.width s * log (Fintype.card S))
      (Flat.width s * log (Fintype.card (InfinitePlace K)))

end OAI.NumberTheory.ABC.HeightPrice
end

section
-- module Solutions.OAIQ844VE.ABC_HeightPrice_Height
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# All-places tensor-power height obstruction

By gluing on a sufficiently large fixed power we get two cheaper
corrections (finite, infinite). The patched obstruction applies.
-/

namespace OAI.NumberTheory.ABC.HeightPrice

open Real NumberField
open OAI.NumberTheory.Transcendence Tensor Arith Gauge
open OAI.NumberTheory.ExtendedRiemannHypothesis Price Price.Height

variable {K X : Type} [Field K] [NumberField K]

open Filter

variable [Finite X] {T : X → K}

theorem blend_mean {a b : Place K → ℝ} {A B : ℝ}
    (ha : HasMean a A) (hb : HasMean b B) (θ : ℝ) :
    HasMean (fun v => blend v θ (a v) (b v)) ((1 - θ) * A + θ * B + 2) :=
  ((ha.const_mul _).add (hb.const_mul _)).add (hasMean_arch _)

end OAI.NumberTheory.ABC.HeightPrice
end

section
-- module Solutions.OAIQ844VE.ABC_HeightPrice_Menu
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Price bound for local choices

Application of `height` by expansion to powers as in the manuscript.
We simplify numerical dependence by using the power operation with
uniform threshold and a crude price summation bound throughout (our
price toll is linear, rather than logarithmic, in the reciprocal of
the saving fraction).
-/

namespace OAI.NumberTheory.ABC.HeightPrice

open Real NumberField
open OAI.NumberTheory.Transcendence Tensor Arith Gauge
open OAI.NumberTheory.ExtendedRiemannHypothesis Price Price.Height

variable {K X : Type} [Field K] [NumberField K]

variable [Finite X]

theorem bound_entries {v : Place K} {T : X → K} {a e : ℝ}
    (h : ∀ x, v.abv (T x) ≤ exp a)
    (he : 0 ≤ e) (hcard : log (Nat.card X) ≤ e) :
    Bound v T (a + Gauge.arch v e) := by
  cases v with
  | fin v =>
    rw [ga_fin, add_zero]
    exact h
  | inf w =>
    rw [ga_inf]
    have hN : (Nat.card X : ℝ) ≤ (exp e) ^ 2 := by
      rw [← exp_nat_mul]
      exact le_trans (le_exp_log _) (exp_le_exp.mpr (by push_cast <;> linarith))
    let := Fintype.ofFinite X
    rw [Bound, archEu, finsum_eq_sum_of_fintype]
    refine sqrt_le_iff.mpr ⟨(exp_pos _).le, ?_⟩
    rw [add_comm, exp_add, mul_pow]
    calc
      _ ≤ ∑ _x : X, (exp a) ^ 2 := Finset.sum_le_sum fun x _ =>
        pow_le_pow_left₀ (w.val.nonneg _) (by
          simpa only [InfinitePlace.coe_apply, Place.abv_inf] using h x) _
      _ = Nat.card X * (exp a) ^ 2 := by simp [Nat.card_eq_fintype_card]
      _ ≤ _ := mul_le_mul_of_nonneg_right hN (sq_nonneg _)

end OAI.NumberTheory.ABC.HeightPrice
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_Arithmetic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.instCoeFunForallTy _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic on the internal numerical sorts

`M.Basic` supplies an ordered semiring of internal naturals, an ordered ring of
internal integers and ordered fields of internal rationals and reals. It also
records logarithm and exponential laws. For an additional field sort `A`,
`M.FieldLaws A` supplies the field laws and `(M.oRat A).toAlgebra` gives the
algebra over the internal rationals.

For transfer to a standard context, express formulas using the basic operations
on the sorts. The bundled structures need not agree definitionally with the
standard ones. In particular, use `nsmul_eq_mul`, `M.ofInt_intCast` and
`M.ofRat_ratCast` to express external scalar operations internally.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} (M : ManySortedModel C) (A : Fam C)

/-! ## Classes -/

export SemiringLaws (ofNat_injective ofNat_zero ofNat_one ofNat_add ofNat_mul)
export RingLaws (ofInt_injective ofInt_zero ofInt_one ofInt_add ofInt_mul ofInt_ofNat)
export FieldLaws (ofRat_zero ofRat_one ofRat_add ofRat_mul ofRat_ofNat ofRat_ofInt)
export OrderLaws (ofNat_le)
export Basic (ofInt_le ofRat_le ofNat_self ofInt_self ofRat_self)
export LogLaws (log_zero log_one log_mul log_div log_inv log_neg_eq_log log_pow' log_le_log
  log_nonneg log_nonpos log_pos log_le_sub_one_of_pos log_exp exp_log exp_zero exp_pos
  exp_add exp_neg exp_le_exp exp_one_lt_three)

/-! ## Installing algebraic structure -/

variable [M.Basic]

@[reducible] instance instLinearOrderR : LinearOrder M.R := inferInstance
instance instIsStrictOrderedRingR : IsStrictOrderedRing M.R := inferInstance

/-! ## Internal casts and towers -/

/-! ## Standard naturals -/

/-! ## Logarithms -/

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_ArithmeticJacobian_Ramification
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two finite-place costs

* `penalty` counts at most one step when coordinates aren't all units.
* `ram` counts (ramification index minus one) steps. Summed with
  local weights, it fits under the log root discriminant.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open OAI.NumberTheory.Transcendence.Arith Filter Function Module

variable {K : Type} [Field K] [NumberField K]

section

lemma step_fin (v : FinPlace K) :
    step v.place = Real.log (v.resPrime.val : ℝ) / v.e := rfl

lemma step_eq_log (v : FinPlace K) :
    step v.place = Real.log v.step := by
  rw [step_fin, ← v.step_pow_e, Real.log_pow]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast v.e_pos.ne')

lemma step_fin_pos (v : FinPlace K) : 0 < step v.place := by
  rw [step_eq_log]
  exact Real.log_pos v.one_lt_step

lemma step_nonneg : ∀ v : Place K, 0 ≤ step v
  | .fin v => (step_fin_pos v).le
  | .inf _ => le_rfl

lemma ram_nonneg : ∀ v : Place K, 0 ≤ ram v
  | .inf _ => le_rfl
  | .fin v => mul_nonneg (Nat.cast_nonneg _) (step_nonneg v.place)

lemma ram_add_step (v : FinPlace K) :
    ram v.place + step v.place = Real.log (v.resPrime.val : ℝ) := by
  change (v.e - 1 : ℕ) * step v.place + _ = _
  rw [← add_one_mul, ← Nat.cast_add_one, Nat.sub_add_cancel v.e_pos, step_eq_log,
    ← Real.log_pow, v.step_pow_e]

end -- public

section Different

open NumberField FractionalIdeal

local notation "δ" => differentIdeal ℤ (𝓞 K)

lemma diff_ne : (δ : FracIdeal K) ≠ 0 :=
  coeIdeal_ne_zero.2 differentIdeal_ne_bot

lemma diff_le (v : FinPlace K) : δ ≤ v.asIdeal ^ (v.e - 1) := by
  have hp := Ideal.under_ne_bot ℤ v.ne_bot
  apply Ideal.dvd_iff_le.1
  apply pow_sub_one_dvd_differentIdeal ℤ _ _ hp
  rw [Ideal.dvd_iff_le, FinPlace.e, ← Ideal.ramificationIdx'_eq_ramificationIdx _ _ hp]
  exact Ideal.le_pow_ramificationIdx'

lemma ram_le (v : FinPlace K) : ram v.place ≤ -Real.log (v.radius δ) := by
  have hd := Real.log_le_log (v.radius_pos diff_ne)
    (v.radius_mono ((coeIdeal_le_coeIdeal K).mpr (diff_le v)))
  have hn : (v.asIdeal : FracIdeal K) ≠ 0 := coeIdeal_ne_zero.2 v.ne_bot
  rw [coeIdeal_pow, map_pow, Real.log_pow, v.radius_eq hn, count_self, zpow_neg, zpow_one,
    Real.log_inv, mul_neg, ← step_eq_log] at hd
  exact (neg_neg _).symm.le.trans (neg_le_neg hd)

lemma ram_zero_cofinite :
    ∀ᶠ v : FinPlace K in cofinite, ram v.place = 0 := by
  filter_upwards [FinPlace.eventually_radius (diff_ne (K := K))] with v hv
  exact le_antisymm (by simpa only [hv, Real.log_one, neg_zero] using ram_le v)
    (ram_nonneg _)

lemma finiteSupport_ram : HasFiniteSupport (ram (K := K)) :=
  eventually_cofinite.mp (Place.eventually_iff_fin.mpr ram_zero_cofinite)

lemma ram_sum_le :
    ∑ᶠ v : Place K, v.weight * ram v ≤ Real.log |discr K| / finrank ℚ K := by
  have hf : HasFiniteSupport (fun v : Place K => v.weight * ram v) :=
    finiteSupport_ram.mul_right _
  rw [Place.finsum_split hf, Finset.sum_eq_zero (fun _ _ => mul_zero _), zero_add]
  have hd := FinPlace.log_absNorm (diff_ne (K := K))
  rw [coeIdeal_absNorm, absNorm_differentIdeal K, Rat.cast_natCast, Nat.cast_natAbs,
    Int.cast_abs] at hd
  rw [hd, div_eq_mul_inv, finsum_mul]
  apply finsum_le_finsum'
  · exact eventually_cofinite.mp <| ram_zero_cofinite.mono fun v hv => mul_eq_zero_of_right _ hv
  · apply eventually_cofinite.mp
    filter_upwards [FinPlace.eventually_radius (diff_ne (K := K))] with v hv
    simp only [hv, Real.log_one, mul_zero, neg_zero, zero_mul]
  · intro v
    refine (mul_le_mul_of_nonneg_left (ram_le v) v.place.weight_pos.le).trans_eq ?_
    rw [Place.weight, div_mul_eq_mul_div, mul_neg, div_eq_mul_inv]
    rfl

end Different

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_StandardNumberField
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Operations on number fields for transfer

Packaging costs as `Finsupp`s lets us calculate with them (`+`, `⊔`, etc.) after
transfer without manually threading finite support (or internality) arguments.

Uses the places and normalizations of `Transcendence.Arith`, including for weighted sums.
Also uses the step and tame ramification charge of `OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification`.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld

open OAI.NumberTheory.Transcendence.Arith
open Filter
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

def prime (v : Place K) : ℕ := v.base.elim 0 Subtype.val

def mask (p : Place K → Prop) (f : Cost K) : Cost K := Finsupp.filter p f

def onSupport (d : Cost K) (f : Place K → ℝ) : Cost K :=
  Finsupp.ofSupportFinite (fun v => if d v = 0 then 0 else f v) <|
    Set.Finite.subset d.hasFiniteSupport fun _ h h' => h (ite_eq_left h')

def ram (K : Type) [Field K] [NumberField K] : Cost K :=
  Finsupp.ofSupportFinite _ OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.finiteSupport_ram

def arch (K : Type) [Field K] [NumberField K] (r : ℝ) : Cost K :=
  Finsupp.ofSupportFinite (fun v => if v.IsInf then r else 0) <|
    eventually_cofinite.mp <| Place.eventually_iff_fin.mpr <|
      .of_forall fun v => ite_eq_right (Place.not_isInf_fin v)

def pull (i : K →+* L) (d : Cost K) : Cost L :=
  Finsupp.ofSupportFinite (fun v => d (v.comap i)) (by
    exact Place.hasFiniteSupport_comap i d.hasFiniteSupport)

end OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_FieldOperations
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCharZeroTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic in a many-sorted model: raw operations

Fix context-indexed number fields `K`, in the sense that `K c` is a
number field for each standard context `c`. In a model we have copies
of the number field and the places as `M.ty K`, `M.Place K`. We also have
a copy `M.Cost K` of the type of finitely supported functions on places,
internal real-valued.

These sorts have the evident operations; below we define them with the
model's primitives, stating no laws. For the theory see
`OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberField`.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta

open Transfer

universe u
variable {C : Type u} (M : ManySortedModel C)
variable (K : Fam C) [∀ c, Field (K c)] [∀ c, NumberField (K c)]
variable (L : Fam C) [∀ c, Field (L c)] [∀ c, NumberField (L c)]

namespace ManySortedModel

/-- Costs (internally finitely supported functions on places). -/
abbrev Cost := M.ty K.cost

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Tame ramification charge, in log units. -/
def ram : M.Cost K :=
  M.fn K.cost ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 296444440859440769981256269) (instOfNatNat (nat_lit 296444440859440769981256269))))) fun c => RealWorld.ram (K c)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Cost imposed at archimedean places. -/
def arch (r : M.R) : M.Cost K :=
  M.fn ((OAI.NumberTheory.EffectiveVojta.Fam.real ⟶ₛ OAI.NumberTheory.EffectiveVojta.Fam.cost K)) ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 161775213832568434715261012) (instOfNatNat (nat_lit 161775213832568434715261012))))) (fun c => RealWorld.arch (K c)) r

variable {K L}

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Mean (weighted sum over places, infinite places totaling weight 1). -/
def mean (f : M.Cost K) : M.R :=
  M.fn ((OAI.NumberTheory.EffectiveVojta.Fam.cost K ⟶ₛ OAI.NumberTheory.EffectiveVojta.Fam.real)) ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 161775225832663434959261219) (instOfNatNat (nat_lit 161775225832663434959261219))))) (fun _ => RealWorld.mean) f

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Cost on an internal set and zero outside. -/
def mask (p : M.ty ((OAI.NumberTheory.EffectiveVojta.Fam.place K ⟶ₛ OAI.NumberTheory.EffectiveVojta.Fam.prop))) (d : M.Cost K) : M.Cost K :=
  M.fn (((OAI.NumberTheory.EffectiveVojta.Fam.place K ⟶ₛ OAI.NumberTheory.EffectiveVojta.Fam.prop) ⟶ₛ OAI.NumberTheory.EffectiveVojta.Fam.cost K ⟶ₛ OAI.NumberTheory.EffectiveVojta.Fam.cost K)) ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 161775225832659434953261234) (instOfNatNat (nat_lit 161775225832659434953261234)))))
    (fun _ => RealWorld.mask) p d

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Internal function made into a cost by restriction to the support of a cost. -/
def onSupport (d : M.Cost K) (f : M.ty ((OAI.NumberTheory.EffectiveVojta.Fam.place K ⟶ₛ OAI.NumberTheory.EffectiveVojta.Fam.real))) : M.Cost K :=
  M.fn ((OAI.NumberTheory.EffectiveVojta.Fam.cost K ⟶ₛ (OAI.NumberTheory.EffectiveVojta.Fam.place K ⟶ₛ OAI.NumberTheory.EffectiveVojta.Fam.real) ⟶ₛ OAI.NumberTheory.EffectiveVojta.Fam.cost K)) ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 11464407368255058711314872) (instOfNatNat (nat_lit 11464407368255058711314872)))))
    (fun _ => RealWorld.onSupport) d f

variable {M}

namespace Cost

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
instance : SMul M.R (M.Cost K) where
  smul r f := M.fn ((OAI.NumberTheory.EffectiveVojta.Fam.real ⟶ₛ OAI.NumberTheory.EffectiveVojta.Fam.cost K ⟶ₛ OAI.NumberTheory.EffectiveVojta.Fam.cost K)) ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 161775231832725435189261511) (instOfNatNat (nat_lit 161775231832725435189261511))))) (fun _ => (· • ·)) r f

end Cost

namespace Hom

variable [Embeds K L]

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Pullback along the map on places. -/
def pull (f : M.Hom K L) (d : M.Cost K) : M.Cost L :=
  M.fn ((OAI.NumberTheory.EffectiveVojta.Fam.hom K L ⟶ₛ OAI.NumberTheory.EffectiveVojta.Fam.cost K ⟶ₛ OAI.NumberTheory.EffectiveVojta.Fam.cost L)) ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 161775228832706435147261475) (instOfNatNat (nat_lit 161775228832706435147261475))))) (fun _ => RealWorld.pull) f d

end Hom

end ManySortedModel
end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_TupleTransfer
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.instCoeFunForallTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCharZeroTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.instEmbedsRat _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transfer of finite tuples

For a fixed type family `A`, a single event identifies external finite tuples
in `M.ty A` with internal lists of standard length, uniformly in the length.
-/

section

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} (A B : Fam C)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def length_list : Event fun M : ManySortedModel C => ∀ l : List (M.ty A),
    M.llength (M.list l) = (l.length : M.N) := by
  exact (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 192598345902232330520472979) (instOfNatNat (nat_lit 192598345902232330520472979)))) fun (x : C) ↦ @List.length (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 489419801062688034669203832) (instOfNatNat (nat_lit 489419801062688034669203832)))) fun (c : C) (n : Nat) ↦ @Nat.cast (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) instNatCastNat n) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 192598345902232330520472979) (instOfNatNat (nat_lit 192598345902232330520472979)))) fun (x : C) ↦ @List.length (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))
    (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 489419801062688034669203832) (instOfNatNat (nat_lit 489419801062688034669203832)))) fun (c : C) (n : Nat) ↦ @Nat.cast (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) instNatCastNat n) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000127001206004014004635) (instOfNatNat (nat_lit 1000127001206004014004635)))) fun (x : C) ↦ Nat.succ) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))
    (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)))))))))))) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (l : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A l)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) l))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 192598345902232330520472979) (instOfNatNat (nat_lit 192598345902232330520472979)))) fun (x : C) ↦ @List.length (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 489419801062688034669203832) (instOfNatNat (nat_lit 489419801062688034669203832)))) fun (c : C) (n : Nat) ↦ @Nat.cast (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) instNatCastNat n) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 192598345902232330520472979) (instOfNatNat (nat_lit 192598345902232330520472979)))) fun (x : C) ↦ @List.length (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 489419801062688034669203832) (instOfNatNat (nat_lit 489419801062688034669203832)))) fun (c : C) (n : Nat) ↦ @Nat.cast (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) instNatCastNat n)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000127001206004014004635) (instOfNatNat (nat_lit 1000127001206004014004635)))) fun (x : C) ↦ Nat.succ) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))
    (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))))))))))) fun (x : C) (x_1 : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (x_2 : Nat) (x_3 : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A x) (h : @Eq Nat (@List.length (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x) x_1) (@Nat.cast Nat instNatCastNat x_2)) ↦ @congrArg Nat Nat (@List.length (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x) x_1) x_2 Nat.succ h) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 192598345902232330520472979) (instOfNatNat (nat_lit 192598345902232330520472979)))) fun (x : C) ↦ @List.length (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 549505719688912258187871387) (instOfNatNat (nat_lit 549505719688912258187871387)))) fun (x : C) ↦ @List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 489419801062688034669203832) (instOfNatNat (nat_lit 489419801062688034669203832)))) fun (c : C)
    (n : Nat) ↦ @Nat.cast (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) instNatCastNat n) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000134001253004122004737) (instOfNatNat (nat_lit 1000134001253004122004737)))) fun (c : C) ↦ @OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (@MulZeroClass.toZero (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) Nat.instMulZeroClass)))))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 192598345902232330520472979) (instOfNatNat (nat_lit 192598345902232330520472979)))) fun (x : C) ↦ @List.length (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 489419801062688034669203832) (instOfNatNat (nat_lit 489419801062688034669203832)))) fun (c : C) (n : Nat) ↦ @Nat.cast
    (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) instNatCastNat n) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))
    (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 192598345902232330520472979) (instOfNatNat (nat_lit 192598345902232330520472979)))) fun (x : C) ↦ @List.length (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 489419801062688034669203832) (instOfNatNat (nat_lit 489419801062688034669203832)))) fun (c : C) (n : Nat) ↦ @Nat.cast
    (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) instNatCastNat n) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000127001206004014004635) (instOfNatNat (nat_lit 1000127001206004014004635)))) fun (x : C) ↦ Nat.succ) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)))))))))))) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (l : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A l)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) l))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 192598345902232330520472979) (instOfNatNat (nat_lit 192598345902232330520472979)))) fun (x : C) ↦ @List.length (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 549505719688912258187871387) (instOfNatNat (nat_lit 549505719688912258187871387)))) fun (x : C) ↦ @List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))
    (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 489419801062688034669203832) (instOfNatNat (nat_lit 489419801062688034669203832)))) fun (c : C) (n : Nat) ↦ @Nat.cast (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) instNatCastNat n) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000134001253004122004737) (instOfNatNat (nat_lit 1000134001253004122004737)))) fun (c : C) ↦ @OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (@MulZeroClass.toZero (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) Nat.instMulZeroClass))))) fun (c : C) ↦ @Eq.refl Nat (@List.length (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) (@List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.of_forall C (@OAI.NumberTheory.EffectiveVojta.Generic.cons C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 192598345902232330520472979) (instOfNatNat (nat_lit 192598345902232330520472979)))) fun (x : C) ↦ @List.length (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 549505719688912258187871387) (instOfNatNat (nat_lit 549505719688912258187871387)))) fun (x : C) ↦ @List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))
    (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 489419801062688034669203832) (instOfNatNat (nat_lit 489419801062688034669203832)))) fun (c : C) (n : Nat) ↦ @Nat.cast (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) instNatCastNat n) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000134001253004122004737) (instOfNatNat (nat_lit 1000134001253004122004737)))) fun (c : C) ↦ @OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (@MulZeroClass.toZero (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) Nat.instMulZeroClass)))))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 192598345902232330520472979) (instOfNatNat (nat_lit 192598345902232330520472979)))) fun (x : C) ↦ @List.length (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))
    (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 489419801062688034669203832) (instOfNatNat (nat_lit 489419801062688034669203832)))) fun (c : C) (n : Nat) ↦ @Nat.cast (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) instNatCastNat n) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 192598345902232330520472979) (instOfNatNat (nat_lit 192598345902232330520472979)))) fun (x : C) ↦ @List.length
    (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 489419801062688034669203832) (instOfNatNat (nat_lit 489419801062688034669203832)))) fun (c : C) (n : Nat) ↦ @Nat.cast (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) instNatCastNat n) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat
    (nat_lit 1000127001206004014004635) (instOfNatNat (nat_lit 1000127001206004014004635)))) fun (x : C) ↦ Nat.succ) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)))))))))))) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (l : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A l)) (@Nat.cast
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) l)))) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) (ticket : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 192598345902232330520472979) (instOfNatNat (nat_lit 192598345902232330520472979)))) fun (x : C) ↦ @List.length (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 549505719688912258187871387)
    (instOfNatNat (nat_lit 549505719688912258187871387)))) fun (x : C) ↦ @List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 489419801062688034669203832) (instOfNatNat (nat_lit 489419801062688034669203832)))) fun (c : C) (n : Nat) ↦ @Nat.cast (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) instNatCastNat n) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000134001253004122004737) (instOfNatNat (nat_lit 1000134001253004122004737)))) fun (c : C) ↦ @OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (@MulZeroClass.toZero (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) Nat.instMulZeroClass))))) M)
    (ticket_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 192598345902232330520472979) (instOfNatNat (nat_lit 192598345902232330520472979)))) fun (x : C) ↦ @List.length (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 489419801062688034669203832) (instOfNatNat (nat_lit 489419801062688034669203832)))) fun (c : C) (n : Nat) ↦ @Nat.cast (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) instNatCastNat n) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))
    (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 192598345902232330520472979) (instOfNatNat (nat_lit 192598345902232330520472979)))) fun (x : C) ↦ @List.length (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 489419801062688034669203832) (instOfNatNat (nat_lit 489419801062688034669203832)))) fun (c : C) (n : Nat) ↦ @Nat.cast (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) instNatCastNat n) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000127001206004014004635) (instOfNatNat (nat_lit 1000127001206004014004635)))) fun (x : C) ↦ Nat.succ) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))))))))))) M)
    (l : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) ↦ @List.rec (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (fun (l : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A l)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) l))) (@Eq.mpr (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)))) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil C M A))
    (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))))) (@id (@Eq Prop (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)))) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil C M A)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))))))
    (@congrArg (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) Prop (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil C M A) (fun (_a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M A _a) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list_nil C M A))) ticket) (fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (xs : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (ih : @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun
    (c : C) ↦ instNatCastNat) (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) xs))) ↦ @Eq.mpr (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs))) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs)))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs))) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) xs) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@id (@Eq Prop (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs))) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs)))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs))) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) xs) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@congrArg Nat Prop (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs)) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) xs)
    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (fun (_a : Nat) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs))) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) _a)) (@List.length_cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs))) (@Eq.mpr (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs))) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) xs) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs))) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) xs) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@id (@Eq Prop (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs))) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) xs) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs))) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M
    (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) xs) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@congrArg (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) Prop (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs)) (fun (_a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M A _a) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) xs) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list_cons C M A x xs))) (ticket_1 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs) (@Nat.rec (fun (x : Nat) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M)
    (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ @MulZeroClass.toZero (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) Nat.instMulZeroClass))) (fun (x : Nat) (k : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.succ C M k) (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) xs)) x ih))) l)))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def append_list : Event fun M : ManySortedModel C => ∀ xs ys : List (M.ty A),
    M.lappend (M.list xs) (M.list ys) = M.list (xs ++ ys) := by
  exact (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 373786579788995080907307903) (instOfNatNat (nat_lit 373786579788995080907307903)))) fun (c : C) (xs ys : List
    (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) ↦ @HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) xs ys) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))
    (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 373786579788995080907307903) (instOfNatNat (nat_lit 373786579788995080907307903)))) fun (c : C) (xs ys : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) ↦ @HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) xs ys) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)))))))))) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (xs ys : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A
    (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) xs ys))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))))
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 373786579788995080907307903) (instOfNatNat (nat_lit 373786579788995080907307903)))) fun (c : C) (xs ys : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) ↦ @HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) xs ys) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons
    (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 373786579788995080907307903) (instOfNatNat (nat_lit 373786579788995080907307903)))) fun (c : C) (xs ys : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) ↦ @HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) xs ys) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))))))))) (@of_eq_true (∀ (a : C) (a_1 : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)
    (a_2 a_3 : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)), @Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a) a_1 (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a))) a_2 a_3)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a) a_1 (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a))) a_2 a_3))) (@Eq.trans Prop (∀ (a : C) (a_1 : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A a) (a_2 a_3 : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)), @Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a) a_1 (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a))) a_2 a_3))
    (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a) a_1 (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a))) a_2 a_3))) (∀ (a : C), True) True (@forall_congr C (fun (a : C) ↦ ∀ (a_1 : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A a) (a_2 a_3 : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)), @Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a) a_1 (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a))) a_2 a_3)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a) a_1 (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a))) a_2 a_3))) (fun (a : C) ↦ True) fun (c : C) ↦ @Eq.trans Prop (∀ (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)
    (a_1 a_2 : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)), @Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) a (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) a_1 a_2)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) a (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) a_1 a_2))) (∀ (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A c), True) True (@forall_congr (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) (fun (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) ↦ ∀ (a_1 a_2 : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)), @Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) a (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@instHAppendOfAppend
    (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) a_1 a_2)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) a (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) a_1 a_2))) (fun (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) ↦ True) fun (x : @OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) ↦ @Eq.trans Prop (∀ (a a_1 : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)), @Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) x (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) a a_1)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) x (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))
    (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) a a_1))) (∀ (a : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)), True) True (@forall_congr (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (fun (a : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) ↦ ∀ (a_1 : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)), @Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) x (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) a a_1)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) x (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) a a_1))) (fun (a : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) ↦ True) fun (arg : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) ↦ @Eq.trans Prop (∀ (a : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)), @Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) x
    (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) arg a)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) x (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) arg a))) (∀ (a : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)), True) True (@forall_congr (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (fun (a : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) ↦ @Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) x (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) arg a)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) x (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))
    (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) arg a))) (fun (a : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) ↦ True) fun (arg_1 : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) ↦ @eq_self (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c) x (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) arg arg_1))) (implies_true (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)))) (implies_true (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)))) (implies_true (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) (implies_true C)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 373786579788995080907307903) (instOfNatNat (nat_lit 373786579788995080907307903)))) fun (c : C) (xs ys : List
    (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) ↦ @HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) xs ys) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 549505719688912258187871387) (instOfNatNat (nat_lit 549505719688912258187871387)))) fun (x : C) ↦ @List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)))))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)))
    (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 373786579788995080907307903) (instOfNatNat (nat_lit 373786579788995080907307903)))) fun (c : C) (xs ys : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) ↦ @HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) xs ys) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 373786579788995080907307903) (instOfNatNat (nat_lit 373786579788995080907307903)))) fun (c : C) (xs ys : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) ↦ @HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) xs ys) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)))))))))) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (xs ys : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) xs ys))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 373786579788995080907307903) (instOfNatNat (nat_lit 373786579788995080907307903)))) fun (c : C) (xs ys : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) ↦ @HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) xs ys) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 549505719688912258187871387) (instOfNatNat (nat_lit 549505719688912258187871387)))) fun (x : C) ↦ @List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))))) (@of_eq_true (∀ (a : C) (a_1 : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)), @Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)) a_1 a_1) (@Eq.trans Prop (∀ (a : C) (a_1 : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)), @Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)) a_1 a_1)
    (∀ (a : C), True) True (@forall_congr C (fun (a : C) ↦ ∀ (a_1 : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)), @Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A a)) a_1 a_1) (fun (a : C) ↦ True) fun (c : C) ↦ @Eq.trans Prop (∀ (a : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)), @Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) a a) (∀ (a : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)), True) True (@forall_congr (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (fun (a : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) ↦ @Eq (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) a a) (fun (a : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) ↦ True) fun (arg : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) ↦ @eq_self (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) arg) (implies_true (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)))) (implies_true C)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.of_forall C (@OAI.NumberTheory.EffectiveVojta.Generic.cons C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 373786579788995080907307903) (instOfNatNat (nat_lit 373786579788995080907307903)))) fun (c : C) (xs ys : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) ↦ @HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))
    (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) xs ys) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 549505719688912258187871387) (instOfNatNat (nat_lit 549505719688912258187871387)))) fun (x : C) ↦ @List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C
    (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)))))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 373786579788995080907307903)
    (instOfNatNat (nat_lit 373786579788995080907307903)))) fun (c : C) (xs ys : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) ↦ @HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) xs ys) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons
    (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 373786579788995080907307903) (instOfNatNat (nat_lit 373786579788995080907307903)))) fun (c : C) (xs ys : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) ↦ @HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) xs ys) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)))))))))) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (xs ys : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) xs ys)))) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) (ticket : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 373786579788995080907307903) (instOfNatNat (nat_lit 373786579788995080907307903)))) fun (c : C) (xs ys : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) ↦ @HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) xs ys) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 549505719688912258187871387) (instOfNatNat (nat_lit 549505719688912258187871387)))) fun (x : C) ↦ @List.nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))))) M) (ticket_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 373786579788995080907307903) (instOfNatNat (nat_lit 373786579788995080907307903)))) fun (c : C) (xs ys : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) ↦ @HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) xs ys) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom
    (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))))
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A x)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) A (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) A))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons
    (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))) (OAI.NumberTheory.EffectiveVojta.Tag.atom
    (@OfNat.ofNat Nat (nat_lit 373786579788995080907307903) (instOfNatNat (nat_lit 373786579788995080907307903)))) fun (c : C) (xs ys : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) ↦ @HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.Fam.ty C A c))) xs ys) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)))))
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C))))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero C (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A) (@List.cons (OAI.NumberTheory.EffectiveVojta.Fam C) A (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)))) (@OAI.NumberTheory.EffectiveVojta.Fam.list C A))))))))) M) (xs ys : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) ↦ @List.rec (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (fun (xs : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))
    (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) xs ys))) (@Eq.mpr (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) ys))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys))
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (@id (@Eq Prop (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) ys))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys))) (@congrArg (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) Prop
    (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) ys) ys (fun (_a : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A _a)) (@List.nil_append (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) ys))) (@Eq.mpr (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys))
    (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil C M A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (@id (@Eq Prop (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil C M A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys))) (@congrArg (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) Prop (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil C M A)
    (fun (_a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend C M A _a (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list_nil C M A))) (ticket (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)))) (fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) (xs : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (ih : @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) xs ys))) ↦ @Eq.mpr (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M
    (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs) ys))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))
    (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) xs ys)))) (@id (@Eq Prop (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs) ys))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys))
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) xs ys))))) (@congrArg (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) Prop (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs) ys) (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) xs ys))
    (fun (_a : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A _a)) (@List.cons_append (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs ys))) (@Eq.mpr (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) xs ys))))
    (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) xs ys)))) (@id (@Eq Prop (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))
    (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) xs ys)))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) xs ys))))) (@congrArg (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) Prop (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs)) (fun (_a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend C M A _a (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) xs ys)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list_cons C M A x xs))) (@Eq.mpr (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x
    (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) xs ys)))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) xs ys)))) (@id (@Eq Prop (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) xs ys)))) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) xs ys)))))
    (@congrArg (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) Prop (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@List.cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A) x (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) xs ys))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) xs ys))) (fun (_a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) _a) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list_cons C M A x (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) xs ys)))) (@Eq.mpr (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) xs ys))))
    (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)))) (@id (@Eq Prop (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) xs ys))))
    (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys))))) (@congrArg (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) Prop (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) xs ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (fun (_a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) ↦ @Eq
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons C M A x _a)) (@Eq.symm (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.list C A)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend C M A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A (@HAppend.hAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@instHAppendOfAppend (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A)) (@List.instAppend (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M A))) xs ys)) ih))) (ticket_1 x (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A xs) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M A ys)))))) xs)))

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Adelic_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic properties of adèlic embeddings and mean

* `light` calculus: the class of place costs dominated by summable functions of
  the place downstairs.
* `light.hasSum`: the global mean is the sum of local means on that class.
* `mean_mono`: monotonicity on that class.
* `mean_arch` and more generally mean of costs supported at one rational place.
* `mean_comap`: mean of a restriction from a number field.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Emb

variable {K L : Type*} [Field K] [Field L]

/-! ## Domination -/

/-! ## Positivity of the mean -/

section

variable [CharZero K] [Algebra.IsAlgebraic ℚ K] {p : Option Nat.Primes}

variable {f g : Emb K → ℝ}

/-! Linearity lemmas in lambda style -/

lemma mean_add (f g : Emb K → ℝ) :
    mean K (fun v ↦ f v + g v) = mean K f + mean K g := map_add _ f g

end

/-! ## Embeddings specified into completed fields -/

end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_AlgHeight_Logs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local estimates and the product formula for embeddings

We use bounds of the form `v.abv x ≤ exp a` (rather than `log (v.abv x) ≤ a`,
to avoid problems at zero). This file gives elementary ways of combining
such bounds, and introduces local contributions to height.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Emb

open Real
variable {K L ι : Type*} [Field K] [Field L] (v : Emb K)

/-! ## Local estimates -/

section

variable {x y : K} {a b : ℝ}

lemma abv_mul_le (hx : v.abv x ≤ exp a) (hy : v.abv y ≤ exp b) :
    v.abv (x * y) ≤ exp (a + b) := by
  rw [map_mul, exp_add]
  exact mul_le_mul hx hy (v.abv.nonneg _) (exp_pos _).le

lemma abv_add_le (hx : v.abv x ≤ exp a) (hy : v.abv y ≤ exp a) :
    v.abv (x + y) ≤ exp (v.arch (log 2) + a) := by
  unfold arch
  split
  · rw [exp_add, exp_log (by norm_num), two_mul]
    exact (v.abv.add_le ..).trans (add_le_add hx hy)
  · rename_i hv
    rw [zero_add]
    exact (v.isNonarchimedean hv x y).trans (max_le hx hy)

end

/-! ## Product formula and integrality -/

/-! ## Local contributions -/

end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_AlgHeight_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Heights of algebraic numbers

* `{projectiveHeight,affineHeight,height}_map`: invariance under embeddings.
* `{projectiveHeight,affineHeight,height}_eq`: computation in any number field via
  Mathlib.
* `Emb.mean_logs`, `Emb.mean_logsAff`: mean local logs.
* `Emb.{projectiveHeight,affineHeight}_le`: height upper bounds via light
  majorants.
* `exists_nat_denom`, `Emb.abv_le`: denominator and (any-place) norm upper
  bounds.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Real
variable {ι K L : Type*} [Field K] [Field L]

/-! ## Mean logs -/

variable [CharZero K]

lemma affineHeight_nonneg (x : ι → K) : 0 ≤ affineHeight x := projectiveHeight_nonneg _

lemma height_nonneg (x : K) : 0 ≤ height x := affineHeight_nonneg _

/-! ## Local bounds and denominators -/

variable [Algebra.IsAlgebraic ℚ K] {x : ι → K}

lemma rel_affineHeight (hx : (Set.range x).Finite) [NumberField (jointField x)] :
    jointDegree x * affineHeight x =
      Height.logHeight (fun o ↦ Option.elim o 1 (jointRep x)) := by
  have ha : affineHeight x = affineHeight (jointRep x) :=
    affineHeight_map (algebraMap (jointField x) K) (jointRep x)
  rw [ha, affineHeight_eq (finiteRange_jointRep hx), jointDegree_eq]
  exact mul_div_cancel₀ _ (by exact_mod_cast (jointDegree_pos hx).ne')

lemma Emb.abv_le_affineHeight (v : Emb K) (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ exp (jointDegree x * affineHeight x) := by
  have := numberField_jointField hx
  rw [rel_affineHeight hx]
  have h := (v.comap (algebraMap (jointField x) K)).place.abv_le_exp_logHeight
    (finiteRange_jointRep hx) i
  rw [Emb.place_abv] at h
  exact h

lemma Emb.abv_le (v : Emb K) (a : K) :
    v.abv a ≤ exp ((minpoly ℚ a).natDegree * height a) := by
  rw [← jointDegree_const (ι := Unit)]
  exact v.abv_le_affineHeight Set.finite_range_const ()

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_AlgHeight_Operations
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Heights of tuples: operations

Throughout, the ambient field here is an algebraic extension of ℚ; one can e.g.
apply these lemmas in a relative algebraic closure. Recall invariance under
embeddings (`affineHeight_map`, etc).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Real Emb
variable {K ι κ : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

/-! ## Arithmetic -/

namespace Emb

namespace Budget

variable {f g : Emb K → ℝ} {a b : ℝ}

lemma add (hf : Budget f a) (hg : Budget g b) :
    Budget (fun v ↦ f v + g v) (a + b) :=
  ⟨hf.light.add hg.light, fun v ↦ add_nonneg (hf.nonneg v) (hg.nonneg v),
    (mean_add f g).trans_le (add_le_add hf.cost hg.cost)⟩

end Budget

lemma budget_arch {a : ℝ} (ha : 0 ≤ a) : Budget (fun v : Emb K ↦ v.arch a) a :=
  ⟨light_arch _, fun v ↦ v.arch_nonneg ha, (mean_arch _).le⟩

end Emb

section Arithmetic

variable {x y : ι → K}

lemma affineHeight_mul_le (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    affineHeight (fun i ↦ x i * y i) ≤ affineHeight x + affineHeight y :=
  ((budget_logsAff hx).add (budget_logsAff hy)).aff fun v i ↦
    v.abv_mul_le (v.abv_le_exp_logsAff hx i) (v.abv_le_exp_logsAff hy i)

lemma affineHeight_add_le (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    affineHeight (fun i ↦ x i + y i) ≤ log 2 + (affineHeight x + affineHeight y) :=
  ((budget_arch (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))).add
    ((budget_logsAff hx).add (budget_logsAff hy))).aff fun v i ↦
    v.abv_add_le ((v.abv_le_exp_logsAff hx i).trans (exp_le_exp.mpr (le_add_of_nonneg_right
      (v.logsAff_nonneg hy))))
      ((v.abv_le_exp_logsAff hy i).trans (exp_le_exp.mpr (le_add_of_nonneg_left
        (v.logsAff_nonneg hx))))

lemma height_mul_le (a b : K) : height (a * b) ≤ height a + height b :=
  affineHeight_mul_le Set.finite_range_const Set.finite_range_const

lemma height_add_le (a b : K) :
    height (a + b) ≤ log 2 + (height a + height b) :=
  affineHeight_add_le Set.finite_range_const Set.finite_range_const

end Arithmetic

/-! ## Lower bounds -/

section

variable (v : Emb K)

lemma Emb.le_abv {a : K} (ha : a ≠ 0) :
    exp (-((minpoly ℚ a).natDegree * height a)) ≤ v.abv a := by
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (v.abv.pos ha), ← map_inv₀, ← height_inv a]
  refine (v.abv_le _).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (height_nonneg _)))
  rw [← jointDegree_const (ι := Unit), ← jointDegree_const (ι := Unit)]
  exact jointDegree_mono Set.finite_range_const fun i ↦ inv_mem (mem_jointField _ i)

lemma Emb.abs_log_abv_le (a : K) :
    |log (v.abv a)| ≤ (minpoly ℚ a).natDegree * height a := by
  by_cases h : a = 0
  · simp [h]
  · rw [abs_le, le_log_iff_exp_le (v.abv.pos h), log_le_iff_le_exp (v.abv.pos h)]
    exact ⟨v.le_abv h, v.abv_le a⟩

end

/-! ## Bounds via integrality -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_JetTransfer
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCharZeroTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transferring the jet estimate

Here we simply transfer the estimate itself to a model. The body is formally
first order; the main work (to come) is in showing this raw transfer gives the right
results about *external* notions of finite tuples, smallness, independence etc.
We also transfer some elementary rules for jets and for `Pair`.
-/

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

universe u

variable {C : Type u}

open ManySortedModel

variable {M : ManySortedModel C}

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def Jet (d : M.N) (x : Vec M) (ξ : Mat M) (D L : M.R)
    (v : M.Q) (t : Vec M) : Prop :=
  M.fn (.nat ⟶ₛ vec ⟶ₛ mat ⟶ₛ .real ⟶ₛ .real ⟶ₛ .rat ⟶ₛ vec ⟶ₛ .prop)
    ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 370129009567838742803073160) (instOfNatNat (nat_lit 370129009567838742803073160))))) (fun _ => World.Jet) d x ξ D L v t

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def Pair (d : M.N) (x y : Vec M) (L : M.R) (n : M.N) (a b : M.Q) : Prop :=
  M.fn (.nat ⟶ₛ vec ⟶ₛ vec ⟶ₛ .real ⟶ₛ .nat ⟶ₛ .rat ⟶ₛ .rat ⟶ₛ .prop)
    ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 284518996526047624893770240) (instOfNatNat (nat_lit 284518996526047624893770240))))) (fun _ => World.Pair) d x y L n a b

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_ArithmeticLimit_Construction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.affineHeight_zero _root_.OAI.NumberTheory.Transcendence.Arith.height_inv _root_.OAI.NumberTheory.Transcendence.Arith.height_neg _root_.OAI.NumberTheory.Transcendence.Arith.height_one _root_.OAI.NumberTheory.Transcendence.Arith.height_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Construction of an arithmetic limit GloballyValuedField

We put a probability density on places in each stage according to local cost sizes.
Taking a limit as in `Spot` gives a GloballyValuedField satisfying product formula for the limiting absolute
values. We also get an integral formula for limits of rescaled totals of other local costs
controlled by the same density.
All limiting places are nonarchimedean and trivial on naturals, by including suitable
controls in the density.
-/

noncomputable section

open Filter MeasureTheory Topology OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit

section NumberField

variable {K : Type} [Field K] [NumberField K]


lemma abs_log_sum (x : K) :
    ∑ᶠ v : Place K, v.weight * |Real.log (v.abv x)| = 2 * height x := by
  rw [← add_zero (∑ᶠ _, _), ← Place.product_formula x, ← finsum_add_distrib,
    height, affineHeight_eq (Set.finite_range _), Place.logHeight_eq _ (Set.finite_range _),
    mul_finsum]
  · refine finsum_congr fun v ↦ ?_
    let f (o : Option Unit) := v.abv (o.elim 1 fun _ ↦ x)
    have hd : (⨆ o, f o) = max 1 (v.abv x) := by
      apply le_antisymm
      · apply ciSup_le
        rintro (_|_) <;> simp [f]
      · exact max_le
          (by simpa [f] using le_ciSup (Set.finite_range f).bddAbove none)
          (le_ciSup (Set.finite_range f).bddAbove (some ()))
    rw [hd]
    rcases le_total 1 (v.abv x) with h|h
    · rw [max_eq_right h, abs_of_nonneg (Real.log_nonneg h)]
      ring
    · rw [max_eq_left h, abs_of_nonpos (Real.log_nonpos (v.abv.nonneg _) h), Real.log_one]
      ring
  · exact (Place.hasFiniteSupport_log x).subset fun v hv h ↦ hv (by simp [h])
  · exact (Place.hasFiniteSupport_log x).subset fun v hv h ↦ hv (by simp [h])

end NumberField

end OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit
end
end


