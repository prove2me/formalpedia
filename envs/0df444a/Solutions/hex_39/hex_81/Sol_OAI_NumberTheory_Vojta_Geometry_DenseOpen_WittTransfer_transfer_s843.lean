-- Prove2me | solution 1 for OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.transfer_s843
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T23:58:03.641079+00:00
-- url     : https://prove2.me/submissions/ed457103-ad74-48d6-95dd-f10a24b4cee2

import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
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
import Mathlib.Order.Filter.AtTopBot.Finite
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
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_a2.hex_4b.Def_OAIQ843VT013

section
-- module Solutions.OAIQ843VT.ABC_Witt_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.NumberTheory.ABC.Witt.W.algHom_map_C _root_.OAI.NumberTheory.ABC.Witt.W.base_map _root_.OAI.NumberTheory.ABC.Witt.W.map_id _root_.OAI.NumberTheory.ABC.Witt.W.map_teich _root_.OAI.NumberTheory.ABC.Witt.WDeg.zero _root_.OAI.NumberTheory.ABC.Witt.WEnergy.zero _root_.OAI.NumberTheory.ABC.Witt.WHomog.zero _root_.OAI.NumberTheory.ABC.Witt.WLow.zero _root_.OAI.NumberTheory.ABC.Witt.base_wx _root_.OAI.NumberTheory.ABC.Witt.expandW_C _root_.OAI.NumberTheory.ABC.Witt.expandW_X _root_.OAI.NumberTheory.ABC.Witt.map_map_map_C _root_.OAI.NumberTheory.ABC.Witt.map_map_wx _root_.OAI.NumberTheory.ABC.Witt.map_shift_wx _root_.OAI.NumberTheory.ABC.Witt.map_waeval_wx _root_.OAI.NumberTheory.ABC.Witt.shift_C _root_.OAI.NumberTheory.ABC.Witt.shift_zero _root_.OAI.NumberTheory.ABC.Witt.slot_wx _root_.OAI.NumberTheory.ABC.Witt.waeval_C _root_.OAI.NumberTheory.ABC.Witt.waeval_X _root_.OAI.NumberTheory.ABC.Witt.waeval_zero _root_.OAI.NumberTheory.ABC.Witt.waeval_zero'
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic identities of Witt vectors

This file covers the pure-slot formulas and basic ring consequences
in §2 of the paper, for the truncated wrapper `W`. We record:
* Disjoint addition and decomposition as sum of single slots.
* Teichmüller multiplication (arbitrary ring).
* Pure-slot multiplication in characteristic `p`.
* API for the filtration by vanishing initial slots.
* Unit criterion and description of multiplication by `p`.

We use Mathlib's full Witt vectors and in particular the projection
and Verschiebung formulas from
`Mathlib.RingTheory.WittVector.Identities`.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Witt.W

variable {p s : ℕ} {R : Type*} [CommRing R]

variable [Fact p.Prime]

/-! ## Full Witt vector auxiliary formulas -/

/-! ## Disjoint addition -/

/-! ## Pure-slot formulas -/

/-! ## Vanishing initial slots -/

variable {m n : ℕ} {x y : W p s R}

namespace Starts

theorem pow [CharP R p] (hx : Starts m x) (k : ℕ) : Starts (k*m) (x^k) := by
  induction k with
  | zero => rw [zero_mul]; exact starts_zero
  | succ _ ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hx

end Starts

section
variable [CharP R p]

theorem pow_s_eq_zero [NeZero s] (h : base x = 0) : x^s = 0 :=
  ((starts_one_iff.mpr h).pow s).eq_zero (by simp)

end

end OAI.NumberTheory.ABC.Witt.W
end
end
end

section
-- module Solutions.OAIQ843VT.ABC_Witt_WeightsBasic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {σ τ R S K ι : Type*} [CommSemiring R] [CommSemiring S] [CommRing K]
variable {d e : ℝ} {w v : σ → ℝ} {m : σ →₀ ℕ} {f g : MvPolynomial σ R}

/-! ## Deg -/

theorem Deg.smul {M : Type*} [SMulZeroClass M R] (hf : Deg w d f) (c : M) :
    Deg w d (c • f) := OnSupp.smul hf c

theorem Deg.scaled (hf : Deg w d f) {c : ℝ} (hc : 0 ≤ c) :
    Deg (c • w) (c * d) f := by
  intro m hm
  rw [weight_smul]
  gcongr; exact hf m hm

theorem Deg.mono_weight (hf : Deg w d f) (h : ∀ i, v i ≤ w i) : Deg v d f :=
  fun m hm => (weight_mono h m).trans (hf m hm)

/-! ## Low -/

/-! ## High -/

/-! ## Homog -/

/-! ## Comparisons -/

/-! ## Ordinary total degrees -/

end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ843VT.ABC_Witt_Expand
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Substituting Witt ring polynomials

Results for the slot expansion of ring polynomials (§2).
These combine with the evaluation bounds to control substitution
into scalar polynomials (e.g. `Deg.waeval_scaled` with `Deg.expandW`).

The weighted degree bounds are reductions to homogeneity on monomials.
The energy bound uses the energy results for ring operations, in
characteristic `p`. Finally the increment bound uses that an increment
in one factor suffices to get the lower weight bound for the product.
It is this bound that enables pulling jet congruences back along
ring polynomials.
-/

section

namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {p s : ℕ} [Fact p.Prime] {σ τ R : Type*} [CommRing R]
variable {w : σ → ℝ} {d : ℝ}

/-! ## Weight and energy -/

omit [Fact p.Prime] in
/-- Obtain a starting energy bound before any substitutions. -/
theorem Deg.to_energy [NeZero s] {f : WP σ s R} (hf : Deg (wt p) d f) :
    Deg (energy p) (((s : ℝ) - 1) * d) f := by
  have hs : 0 ≤ (s : ℝ) - 1 :=
    sub_nonneg.mpr (Nat.one_le_cast.mpr (NeZero.one_le (n := s)))
  refine (hf.scaled hs).mono_weight fun i =>
    mul_le_mul_of_nonneg_right ?_ (wt_nonneg p i)
  rw [le_sub_iff_add_le]
  exact_mod_cast i.2.isLt

/-! ## Increments and pullback -/

end OAI.NumberTheory.ABC.Witt
end
end

section
-- module Solutions.OAIQ843VT.HenselianPair_Etale
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Étale lifting for Henselian pairs

The simple-root criterion, Zariski's main theorem and matrix algebra
give a lift of an étale point over the quotient by a Henselian ideal.
-/

namespace OAI.RingTheory.HenselianPair

open Polynomial Function
open scoped TensorProduct

universe u v

variable {A R S B : Type*} [CommRing A] [CommRing R] [CommRing S] [CommRing B]

section Separator

variable [Algebra R S] [Algebra R A] [Algebra.FormallyUnramified R S] [Algebra.EssFiniteType R S]

private theorem separator (f g : S →ₐ[R] A) (p : A →+* B)
    (h : ∀ x, p (f x) = p (g x)) :
    ∃ e : A, p e = 1 ∧ ∀ x, e * (f x - g x) = 0 := by
  have hid : IsIdempotentElem (KaehlerDifferential.ideal R S) :=
    (Ideal.cotangent_subsingleton_iff _).mp (inferInstanceAs (Subsingleton Ω[S⁄R]))
  obtain ⟨e, he, he'⟩ := (Ideal.isIdempotentElem_iff_of_fg _
    (KaehlerDifferential.ideal_fg R S)).mp hid
  let l : S ⊗[R] S →ₐ[R] A := Algebra.TensorProduct.lift f g (fun _ _ => .all ..)
  let m := Algebra.TensorProduct.lmul' R (S:=S)
  refine ⟨l (1-e), ?_, fun x => ?_⟩
  · have hem : e ∈ KaehlerDifferential.ideal R S := he'.symm ▸ Submodule.mem_span_singleton_self _
    have hm : m e = 0 := hem
    have eq (t) : p (l t) = p (f (m t)) := by
      induction t with
      | zero => simp
      | add _ _ ia ib => simp only [map_add, ia, ib]
      | tmul => simp [m, l, h]
    simp only [map_sub, map_one, eq, hm, map_zero, sub_zero]
  · have hx : x ⊗ₜ[R] (1:S) - (1:S) ⊗ₜ[R] x ∈ KaehlerDifferential.ideal R S := by
      change m _ = 0
      simp [m]
    rw [he'] at hx
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hx
    have eq := congrArg l hz
    simp only [l, map_sub, Algebra.TensorProduct.lift_tmul, map_one, mul_one, one_mul] at eq
    rw [eq]
    change _ * l _ = _
    rw [← map_mul, ← mul_assoc, sub_mul, he.eq, one_mul, sub_self, zero_mul, map_zero]

end Separator

variable [Algebra A S] (I : Ideal A)

private theorem separatorPoint [Algebra.Etale A S] (f : S →ₐ[A] A ⧸ I) :
    ∃ e : S, f e = 1 ∧ ∀ x, f x = 0 → e*x ∈ I.map (algebraMap A S) := by
  let J := I.map (algebraMap A S)
  have hJ : J ≤ RingHom.ker f := Ideal.map_le_iff_le_comap.mpr <| by
    intro a ha
    change f (algebraMap _ _ a) = _
    rw [f.commutes]; exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
  let p := Ideal.Quotient.lift J f.toRingHom (fun _ hx => hJ hx)
  let r := Ideal.quotientMapₐ (I:=I) J (Algebra.ofId A S)
    (fun _ ha => Ideal.mem_map_of_mem (algebraMap A S) ha)
  have pr (x) : p (r x) = x := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact f.commutes a
  obtain ⟨e, he, he'⟩ := separator (Ideal.Quotient.mkₐ A J) (r.comp f) p
    (fun x => (pr (f x)).symm)
  obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective e
  refine ⟨e, he, fun x hx => Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  specialize he' x
  rw [AlgHom.comp_apply, hx, map_zero, sub_zero] at he'
  rwa [map_mul]

/-- Common denominator integralizing a finite set, normalized to 1 at the point.
Patch the denominators from ZMT. -/
private theorem denominator [Algebra.Etale A S] (f : S →ₐ[A] A ⧸ I) (s : Finset S) :
    ∃ d, f d = 1 ∧ ∀ x ∈ s, IsIntegral A (d*x) := by
  let M : Ideal (A ⧸ I) := {
    carrier := {a | ∃ d, f d = a ∧ ∀ x ∈ s, IsIntegral A (d*x)}
    zero_mem' := ⟨0, map_zero _, fun _ _ => by rw [zero_mul]; exact isIntegral_zero⟩
    add_mem' := by
      rintro _ _ ⟨d, rfl, h⟩ ⟨d', rfl, h'⟩
      exact ⟨_, map_add .., fun x hx => by rw [add_mul]; exact (h x hx).add (h' x hx)⟩
    smul_mem' := by
      rintro a _ ⟨d, rfl, h⟩
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      refine ⟨algebraMap A S a * d, ?_, fun x hx => ?_⟩
      · rw [map_mul, f.commutes]; rfl
      · rw [mul_assoc]; exact (isIntegral_algebraMap).mul (h x hx)
  }
  change 1 ∈ M
  rw [← Ideal.eq_top_iff_one]
  by_contra h
  obtain ⟨p, hp, hmp⟩ := Ideal.exists_le_maximal M h
  let q := p.comap f
  obtain ⟨d, hd, hd', hd''⟩ := Algebra.zariskisMainProperty_iff.mp
    (Algebra.ZariskisMainProperty.of_finiteType (R:=A) q)
  choose n hn using hd''
  apply hd
  apply (inferInstance : q.IsPrime).mem_of_pow_mem (s.sup n)
  apply hmp
  refine ⟨_, rfl, fun x hx => ?_⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f:=n) hx)
  rw [hm, add_comm, pow_add, mul_assoc]
  exact (hd'.pow m).mul (hn x)

private theorem finiteModel [Algebra.Etale A S] (f : S →ₐ[A] A ⧸ I) :
    ∃ (B : Subalgebra A S) (d : S), Module.Finite A B ∧
      f d = 1 ∧ d ∈ B ∧ ∀ y, ∃ n : ℕ, d ^ n * y ∈ B := by
  classical
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out (R:=A) (A:=S))
  obtain ⟨d, hd, h⟩ := denominator I f (insert 1 s)
  let B := Algebra.adjoin A ((d * ·) '' ↑(insert 1 s))
  have hB (x) (hx : x ∈ insert 1 s) : d*x ∈ B := Algebra.subset_adjoin ⟨x, hx, rfl⟩
  have hdB : d ∈ B := mul_one d ▸ hB 1 (by simp)
  refine ⟨B, d, Algebra.finite_adjoin_of_finite_of_isIntegral
    ((Finset.finite_toSet _).image _) ?_, hd, hdB, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact h x hx
  intro y
  have hy : y ∈ Algebra.adjoin A (s : Set S) := hs.symm ▸ trivial
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, (pow_one d).symm ▸ hB x (Finset.mem_insert_of_mem hx)⟩
  | algebraMap => exact ⟨0, by rw [pow_zero, one_mul]; exact B.algebraMap_mem _⟩
  | add _ _ _ _ i j =>
    obtain ⟨n, hn⟩ := i; obtain ⟨m, hm⟩ := j
    refine ⟨n+m, ?_⟩
    rw [pow_add, mul_add]
    exact B.add_mem (by rw [mul_comm (d^n), mul_assoc]; exact B.mul_mem (B.pow_mem hdB _) hn)
      (by rw [mul_assoc]; exact B.mul_mem (B.pow_mem hdB _) hm)
  | mul _ _ _ _ i j =>
    obtain ⟨n, hn⟩ := i; obtain ⟨m, hm⟩ := j
    exact ⟨n+m, by rw [pow_add, mul_mul_mul_comm]; exact B.mul_mem hn hm⟩

open Filter in
/-- Find finite module M, x in M multiplying it into itself with rank-one
specialization; powers of x also send any element into M. -/
private theorem model [Algebra.Etale A S] (f : S →ₐ[A] A ⧸ I) :
    ∃ (M : Submodule A S) (x : S), M.FG ∧ x ∈ M ∧ f x = 1 ∧
      (∀ y ∈ M, ∀ a, Ideal.Quotient.mk I a = f y → x*y - a • x ∈ I • M) ∧
      (∀ y, ∃ n : ℕ, x^n * y ∈ M) := by
  obtain ⟨B, d, hfin, h1, hd, h⟩ := finiteModel I f
  obtain ⟨e, he, hsep⟩ := separatorPoint I f
  let M := B.toSubmodule
  have hB (y) : ∀ᶠ n : ℕ in atTop, d^n*y ∈ M := by
    obtain ⟨m, hm⟩ := h y
    refine (eventually_ge_atTop m).mono fun n hn => ?_
    rw [← Nat.sub_add_cancel hn, pow_add, mul_assoc]
    exact B.mul_mem (B.pow_mem hd _) hm
  have hI (y) (hy : y ∈ I • (⊤ : Submodule A S)) :
      ∀ᶠ n : ℕ in atTop, d^n*y ∈ I • M :=
    Submodule.smul_induction_on hy
      (fun a ha b _ => (hB b).mono fun n hn => by
        rw [mul_smul_comm]; exact Submodule.smul_mem_smul ha hn)
      (fun _ _ i j => (i.and j).mono fun n hn => by rw [mul_add]; exact add_mem hn.1 hn.2)
  have fg : M.FG := Module.Finite.iff_fg.mp hfin
  obtain ⟨s, hs⟩ := fg
  have htest (y : S) : ∀ᶠ n : ℕ in atTop,
      ∃ a, Ideal.Quotient.mk I a = f y ∧ d^n*e*y - a • (d^n*e) ∈ I • M := by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (f y)
    have hfy : f (y - algebraMap A S a) = 0 := by
      rw [map_sub, f.commutes, sub_eq_zero]; exact ha.symm
    refine (hI (e * (y - algebraMap A S a)) ?_).mono fun n hn => ⟨a, ha, ?_⟩
    swap
    · rwa [Algebra.smul_def a, mul_comm (algebraMap _ _ _), ← mul_sub, mul_assoc]
    · rw [Ideal.smul_top_eq_map]
      exact hsep _ hfy
  obtain ⟨m, hm⟩ := h e
  obtain ⟨n, hn, hxe, hx⟩ := ((eventually_ge_atTop (m+1)).and
    ((hB e).and (eventually_all.mpr (fun y : s => htest y)))).exists
  let x := d^n*e
  refine ⟨M, x, ⟨s, hs⟩, hxe, by simp [x, h1, he], fun y hy a ha => ?_, fun y => ?_⟩
  · have hr : ∃ a, Ideal.Quotient.mk I a = f y ∧ x*y - a • x ∈ I • M := by
      clear ha a
      rw [← hs] at hy
      induction hy using Submodule.span_induction with
      | mem z hz => exact hx ⟨z, hz⟩
      | zero => exact ⟨0, by simp⟩
      | add _ _ _ _ i j =>
        obtain ⟨a, ha, ha'⟩ := i
        obtain ⟨b, hb, hb'⟩ := j
        exact ⟨a+b, by rw [map_add, map_add, ha, hb], by
          rw [mul_add, add_smul, add_sub_add_comm]; exact add_mem ha' hb'⟩
      | smul c _ _ i =>
        obtain ⟨a, ha, ha'⟩ := i
        refine ⟨c*a, ?_, ?_⟩
        · rw [map_mul, map_smul, ha, Algebra.smul_def]; rfl
        · rw [mul_smul_comm, mul_smul, ← smul_sub]; exact Submodule.smul_mem _ _ ha'
    obtain ⟨b, hb, hb'⟩ := hr
    rw [← sub_add_cancel (x*y - _) (b • x - a • x), sub_sub_sub_cancel_right, ← sub_smul]
    exact add_mem hb' (Submodule.smul_mem_smul (Ideal.Quotient.eq.mp (hb.trans ha.symm)) hxe)
  · obtain ⟨k, hk⟩ := h y
    have hx' : x = (d^(n-(m+1)) * (d^m*e)) * d := by
      rw [mul_assoc, mul_assoc, mul_comm e, ← mul_assoc (d ^ m), ← pow_succ, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel hn]
    refine ⟨k, ?_⟩
    rw [hx', mul_pow, mul_assoc]
    exact B.mul_mem (B.pow_mem (B.mul_mem (B.pow_mem hd _) hm) k) hk

theorem exists_combination {D ι : Type*} [AddCommMonoid D] [Module A D]
    [Fintype ι] (s : ι → D) (d : D) (hd : d ∈ I • Submodule.span A (Set.range s)) :
    ∃ c : ι → A, (∀ i, c i ∈ I) ∧ ∑ i, c i • s i = d := by
  refine Submodule.smul_induction_on hd (fun a ha y hy => ?_) (fun _ _ h k => ?_)
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hy
    exact ⟨fun i => a*c i, fun _ => Ideal.mul_mem_right _ _ ha, by
      rw [Finset.smul_sum]; simp_rw [mul_smul]⟩
  · obtain ⟨c, hc, rfl⟩ := h
    obtain ⟨d, hd, rfl⟩ := k
    exact ⟨fun i => c i + d i, fun i => add_mem (hc i) (hd i), by
      simp_rw [add_smul, Finset.sum_add_distrib]⟩

open Matrix in
private lemma ch {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : Matrix ι ι A) (v : ι → S) (x : S)
    (h : ∀ j, ∑ i, N i j • v i = x * v j) (j) :
    aeval x N.charpoly * v j = 0 := by
  let T := (aeval x).mapMatrix N.charmatrix
  have eq : T = diagonal (fun _ => x) - N.map (algebraMap A S) := by
    ext i k
    change aeval x (N.charmatrix i k) = _
    rw [charmatrix_apply]
    by_cases i = k <;> simp [*]
  have hv : v ᵥ* T = 0 := by
    rw [eq, vecMul_sub, sub_eq_zero]
    funext k
    rw [vecMul_diagonal, mul_comm, ← h]
    exact Finset.sum_congr rfl (fun i _ => by rw [Algebra.smul_def, mul_comm]; rfl)
  have hz := congrArg (fun u => u ᵥ* T.adjugate) hv
  rw [vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one, zero_vecMul] at hz
  rw [charpoly, AlgHom.map_det]
  exact congrFun hz j

private lemma polynomial
    (f : S →ₐ[A] A ⧸ I) (M : Submodule A S) (x : S) (fg : M.FG)
    (hx : x ∈ M) (hf : f x = 1)
    (h : ∀ y ∈ M, ∀ a, Ideal.Quotient.mk I a = f y → x*y - a • x ∈ I • M) :
    ∃ (P : A[X]) (n : ℕ), P.Monic ∧
      P.map (Ideal.Quotient.mk I) = (X-1)*X^n ∧ aeval x P * x = 0 := by
  obtain ⟨n, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp fg
  let v : Fin (n+1) → S := Fin.cons x s
  have hv (i) : v i ∈ M := by
    cases i using Fin.cases with
    | zero => exact hx
    | succ i =>
      rw [← hs]; exact Submodule.subset_span ⟨i, by simp [v]⟩
  choose a ha using fun i => Ideal.Quotient.mk_surjective (f (v i))
  choose c hc hc' using fun j => exists_combination I s _
    (hs.symm ▸ h _ (hv j) _ (ha j))
  let N : Matrix (Fin (n+1)) (Fin (n+1)) A :=
    Matrix.of (fun i j => (Fin.cons (a j) (c j) : Fin (n+1) → A) i)
  let N' := N.map (Ideal.Quotient.mk I)
  have hzero (i : Fin n) (j) : N' i.succ j = 0 := by
    simpa [N', N] using Ideal.Quotient.eq_zero_iff_mem.mpr (hc j i)
  have h₀ : N' 0 0 = 1 := (ha 0).trans hf
  refine ⟨N.charpoly, n, N.charpoly_monic, ?_, ch N v x (fun j => ?_) 0⟩
  · rw [← Matrix.charpoly_map, Matrix.charpoly_of_isUpperTriangular N', Fin.prod_univ_succ]
    · simp [hzero, h₀]
    · intro i j hlt
      cases i using Fin.cases with
      | zero => exact (not_lt_of_ge (Fin.zero_le _) hlt).elim
      | succ => exact hzero ..
  · rw [Fin.sum_univ_succ]
    simpa [N, v] using (congrArg (a j • x + ·) (hc' j))

theorem isUnit [HenselianRing A I] (a : A)
    (ha : IsUnit (Ideal.Quotient.mk I a)) : IsUnit a :=
  letI := isLocalHom_of_le_jacobson_bot I HenselianRing.jac
  isUnit_of_map_unit _ _ ha

private lemma eigen [HenselianRing A I] (f : S →ₐ[A] A ⧸ I)
    (x : S) (hf : f x = 1)
    (P : A[X]) (n : ℕ) (hm : P.Monic)
    (h : P.map (Ideal.Quotient.mk I) = (X-1)*X^n)
    (hz : aeval x P * x = 0) :
    ∃ (e : S) (a : A), f e = 1 ∧ IsUnit a ∧ x * e = a • e := by
  have hp : P.eval 1 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← eval_map_apply, h]
    simp
  have hd : Ideal.Quotient.mk I ((derivative P).eval 1) = 1 := by
    rw [← eval_map_apply, ← derivative_map, h]; simp
  obtain ⟨a, ha, h₁⟩ := HenselianRing.is_henselian P hm 1 hp (hd.symm ▸ isUnit_one)
  rw [← Ideal.Quotient.eq, map_one] at h₁
  obtain ⟨Q, hq⟩ := dvd_iff_isRoot.mpr ha
  have hQ : Ideal.Quotient.mk I (Q.eval 1) = 1 := by
    rw [hq, derivative_mul, eval_add, eval_mul, eval_mul, eval_sub, eval_X,
      eval_C, map_add, map_mul, map_mul, map_sub, map_sub, h₁] at hd
    simpa using hd
  refine ⟨aeval x Q * x, a, ?_, isUnit I _ (h₁.symm ▸ isUnit_one), ?_⟩
  · rw [map_mul, ← aeval_algHom_apply, hf, mul_one]
    simpa using (show aeval (algebraMap A (A ⧸ I) 1) Q = 1 by
      rw [aeval_algebraMap_apply]; exact hQ)
  · rw [hq, map_mul, map_sub, aeval_X, aeval_C, mul_assoc, sub_mul, sub_eq_zero] at hz
    rwa [Algebra.smul_def]

variable [HenselianRing A I]

private lemma cyclic [Algebra.Etale A S] (f : S →ₐ[A] A ⧸ I) :
    ∃ e : S, f e = 1 ∧ ∀ y : S, y*e ∈ A ∙ e := by
  obtain ⟨M, x, fg, hx, hf, h, h'⟩ := model I f
  obtain ⟨P, n, hP, sp, hz⟩ := polynomial I f M x fg hx hf h
  obtain ⟨e, a, he, ua, hxe⟩ := eigen I f x hf P n hP sp hz
  have eq (y) : x*y*e = a • (y*e) := by
    rw [mul_comm x, mul_assoc, hxe, mul_smul_comm]
  let N := M.map (LinearMap.mulRight A e)
  have hN : N ≤ A ∙ e := by
    apply Submodule.le_of_le_smul_of_le_jacobson_bot (fg.map _) (HenselianRing.jac (I:=I))
    rintro _ ⟨y, hy, rfl⟩
    apply (Submodule.smul_mem_iff_of_isUnit _ ua).mp
    change a • (y*e) ∈ _
    rw [← eq, ← Submodule.map_smul'']
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (f y)
    refine Submodule.mem_sup.mpr ⟨b • (x*e), ?_, (x*y - b • x)*e, ⟨_, h y hy _ hb, rfl⟩, ?_⟩
    · rw [hxe, ← mul_smul]; exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
    · rw [sub_mul, smul_mul_assoc, add_sub_cancel]
  refine ⟨e, he, fun y => ?_⟩
  obtain ⟨m, hm⟩ := h' y
  induction m generalizing y with
  | zero =>
    rw [pow_zero, one_mul] at hm
    exact hN ⟨_, hm, rfl⟩
  | succ m ih =>
    rw [pow_succ, mul_assoc] at hm
    apply (Submodule.smul_mem_iff_of_isUnit _ ua).mp
    rw [← eq]
    exact ih _ hm

private lemma regular [Module.Flat A S] (f : S →ₐ[A] A ⧸ I)
    (e : S) (he : f e = 1) (a b : A) (h : a • e = b • e) : a = b := by
  obtain ⟨k, c, y, hc, hz⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f:=fun _ : Unit => a-b) (x:=fun _ => e) (by simp [sub_smul, h])
  choose r hr using fun j => Ideal.Quotient.mk_surjective (f (y j))
  have hu : IsUnit (∑ j, c () j * r j) := by
    apply isUnit I
    have eq : Ideal.Quotient.mk I (∑ j, c () j * r j) = 1 := by
      rw [← he, show e = _ from hc (), map_sum, map_sum]
      exact Finset.sum_congr rfl (fun j _ => by
        rw [map_mul, hr, map_smul, Algebra.smul_def]; rfl)
    exact eq.symm ▸ isUnit_one
  apply sub_eq_zero.mp
  apply hu.mul_left_eq_zero.mp
  rw [Finset.mul_sum]
  exact Finset.sum_eq_zero fun j _ => by
    rw [← mul_assoc, show (a-b)*c () j = 0 from by simpa using hz j, zero_mul]

theorem etale_lift [Algebra.Etale A S] (f : S →ₐ[A] A ⧸ I) :
    ∃ g : S →ₐ[A] A, ∀ y, Ideal.Quotient.mk I (g y) = f y := by
  obtain ⟨e, he, h⟩ := cyclic I f
  choose g hg using fun y => Submodule.mem_span_singleton.mp (h y)
  refine ⟨{ toFun := g
            map_one' := regular I f e he _ _ (by rw [hg, one_mul, one_smul])
            map_zero' := regular I f e he _ _ (by rw [hg, zero_mul, zero_smul])
            map_mul' := fun y z => regular I f e he _ _ (by
              rw [hg, mul_assoc, ← hg z, mul_smul_comm, ← hg y, ← mul_smul, mul_comm])
            map_add' := fun y z => regular I f e he _ _ (by rw [hg, add_mul, add_smul, hg, hg])
            commutes' := fun a => regular I f e he _ _ (by rw [hg, Algebra.smul_def]; rfl) },
    fun y => ?_⟩
  have hy := congrArg f (hg y)
  rw [map_smul, map_mul, he, Algebra.smul_def, mul_one, mul_one] at hy
  exact hy

end OAI.RingTheory.HenselianPair
end

section
-- module Solutions.OAIQ843VT.HenselianPair_Lifting
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Smooth lifting for Henselian pairs

Points of smooth affine schemes lift across Henselian ideals. The
Henselian property persists under integral extensions and passage to
an ideal contained in the radical of the original ideal.
-/

namespace OAI.RingTheory.HenselianPair

open Function

variable {R A S : Type*} [CommRing R] [CommRing A] [CommRing S] (I : Ideal A)

section Smooth

open MvPolynomial

variable {ι : Type*}

open Algebra in
private lemma lift_presented [Finite ι] [Algebra A S] [HenselianRing A I]
    (P : PreSubmersivePresentation A S ι ι)
    (f : S →ₐ[A] A ⧸ I) (h : IsUnit (f P.jacobian)) :
    ∃ g : S →ₐ[A] A, ∀ y, Ideal.Quotient.mk I (g y) = f y := by
  let L := Localization.Away P.jacobian
  let Q := PreSubmersivePresentation.comp (.localizationAway L P.jacobian) P
  have hQ : IsUnit Q.jacobian := by
    have u : IsUnit (algebraMap S L P.jacobian) := IsLocalization.Away.algebraMap_isUnit _
    simp [Q, Algebra.smul_def, -isUnit_map_iff, u]
  have : IsStandardSmoothOfRelativeDimension 0 A L :=
    SubmersivePresentation.isStandardSmoothOfRelativeDimension ⟨Q, hQ⟩ (Nat.sub_self _)
  have hf (y : Submonoid.powers P.jacobian) : IsUnit (f y) := by
    obtain ⟨_, n, rfl⟩ := y
    change IsUnit (f (P.jacobian ^ n))
    rw [map_pow]
    exact h.pow n
  obtain ⟨g, hg⟩ := etale_lift (S:=L) I (IsLocalization.liftAlgHom hf)
  exact ⟨g.comp (IsScalarTower.toAlgHom A S L),
    fun y => (hg _).trans (IsLocalization.lift_eq hf y)⟩

open Algebra in
private lemma jac [Finite ι] [Algebra A S] (P : PreSubmersivePresentation A S ι ι)
    (f : S →ₐ[A] A ⧸ I)
    (hdiag : ∀ i j, f (aeval P.val (pderiv (P.map i) (P.relation j))) =
      by classical exact (if i=j then 1 else 0)) :
    f P.jacobian = 1 := by
  classical
  let := Fintype.ofFinite ι
  let D : Matrix ι ι (MvPolynomial ι A) := Matrix.of fun i j =>
    pderiv (P.map i) (P.relation j)
  have h : (f.comp (aeval P.val)).mapMatrix D = 1 := by
    ext i j; rw [Matrix.one_apply]; exact hdiag i j
  have he : P.jacobiMatrix = D := by
    ext i j : 1
    exact P.jacobiMatrix_apply _ _
  rw [P.jacobian_eq_jacobiMatrix_det, P.algebraMap_apply, he]
  change (f.comp (aeval P.val)) D.det = _
  rw [AlgHom.map_det, h, Matrix.det_one]

open Algebra in
private lemma fixed [HenselianRing A I] [Finite ι]
    (H : ι → MvPolynomial ι A) (a : ι → A)
    (ha : ∀ i, a i - aeval a (H i) ∈ I)
    (hd : ∀ i j, aeval a (pderiv i (H j)) = 0) :
    ∃ g : MvPolynomial ι A →ₐ[A] A, (∀ i, g (X i) = g (H i)) ∧
      ∀ p, Ideal.Quotient.mk I (g p) = Ideal.Quotient.mk I (aeval a p) := by
  let v := fun i => X i - H i
  let J := Ideal.span (Set.range v)
  let P := PreSubmersivePresentation.naive (v:=v) id injective_id
  classical
  have hJ : J ≤ Ideal.comap (aeval a) I := Ideal.span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    change aeval a (X i - H i) ∈ I
    rw [map_sub, aeval_X]; exact ha i)
  let f := Ideal.quotientMapₐ (I:=J) I (aeval a) hJ
  have hj : f P.jacobian = 1 := by
    apply jac
    have eq : aeval P.val = Ideal.Quotient.mkₐ A J := by
      ext i
      rw [aeval_X]
      rfl
    intro i j
    rw [eq]
    change Ideal.Quotient.mk I (aeval a (pderiv i (X j - H j))) = _
    rw [map_sub, map_sub, hd]
    by_cases hi : i = j <;> simp [pderiv_X, hi]
  obtain ⟨g, hg⟩ := lift_presented I P f (hj.symm ▸ isUnit_one)
  refine ⟨g.comp (Ideal.Quotient.mkₐ A J), fun i => congrArg g ?_, fun p => hg _⟩
  exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨i, rfl⟩)

-- Applying 1-D for the Euler field centered at a kills linear terms.
private theorem euler (a : ι → A) :
    ∃ D : Derivation A (MvPolynomial ι A) (MvPolynomial ι A),
      (∀ p, aeval a (D p) = 0) ∧
      ∀ i p, aeval a (pderiv i (D p)) = aeval a (pderiv i p) := by
  let D := mkDerivation A (fun i => X i - C (a i))
  have hz (p) : aeval a (D p) = 0 := by
    induction p using MvPolynomial.induction_on with
    | C => simp [D]
    | add => rw [map_add, map_add]; simp only [*, zero_add]
    | mul_X p j ih =>
      rw [D.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, ih]
      simp [D]
  refine ⟨D, hz, fun i p => ?_⟩
  induction p using MvPolynomial.induction_on with
  | C => simp [D]
  | add => simp only [map_add, *]
  | mul_X p j ih =>
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    simp only [pderiv_mul, map_add, map_mul, hz, ih]
    rw [show D (X j) = _ from mkDerivation_X .., map_sub, pderiv_C, sub_zero]
    ring

private theorem infinitesimal [Algebra A S] [Algebra.FormallySmooth A S]
    (π : MvPolynomial ι A →ₐ[A] S) (hπ : Surjective π) :
    ∃ t : MvPolynomial ι A →ₐ[A] MvPolynomial ι A, (∀ p, π (t p) = π p) ∧
      ∀ p, π p = 0 → t p ∈ RingHom.ker π * RingHom.ker π := by
  let J := RingHom.ker π
  let q := Ideal.Quotient.mkₐ A (J * J)
  let g := Ideal.Quotient.liftₐ (J * J) π
    (fun _ hx => (Ideal.mul_le_left (I:=J) (J:=J)) hx)
  have sur : Surjective g := by
    intro x; obtain ⟨p, rfl⟩ := hπ x; exact ⟨q p, rfl⟩
  have nil : IsNilpotent (RingHom.ker g) := by
    refine ⟨2, ?_⟩
    rw [pow_two (RingHom.ker g)]
    apply le_bot_iff.mp
    apply Ideal.mul_le.mpr
    intro x hx y hy
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨p', rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_mul (show p ∈ J from hx) hy)
  let s := Algebra.FormallySmooth.liftOfSurjective (.id A S) g sur nil
  choose v hv using fun i => Ideal.Quotient.mk_surjective (s (π (X i)))
  have eq : q.comp (aeval v) = s.comp π := by
    ext i
    rw [AlgHom.comp_apply, aeval_X]
    exact hv i
  refine ⟨aeval v, fun p => ?_, fun p hp => ?_⟩
  · change g (q _) = _
    rw [← AlgHom.comp_apply q, eq, AlgHom.comp_apply]
    exact Algebra.FormallySmooth.liftOfSurjective_apply _ g sur nil _
  · apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q _ = _
    rw [← AlgHom.comp_apply, eq, AlgHom.comp_apply, hp, map_zero]

-- Taylor congruence evaluated at the fixed point g.
private theorem correct
    (J : Ideal (MvPolynomial ι A)) (g : MvPolynomial ι A →ₐ[A] A)
    (hle : J.map g ≤ I)
    (t : MvPolynomial ι A →ₐ[A] MvPolynomial ι A)
    (ht : ∀ p, t p - p ∈ J) (ht' : ∀ p ∈ J, t p ∈ J * J)
    (D : Derivation A (MvPolynomial ι A) (MvPolynomial ι A))
    (hz : ∀ p, g (D p) ∈ I)
    (he : ∀ i, g (X i) = g (t (X i) - D (t (X i)))) :
    J.map g ≤ I * J.map g := by
  let K := I * J.map g
  have err (p) : g (t p) - g p - g (D (t p)) ∈ K := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [show t (C a) = _ from t.commutes a, D.map_algebraMap, map_zero]
      change g (C a) - _ - _ ∈ _
      simp
    | add p q ih jh =>
      simpa only [map_add, add_sub_add_comm] using (add_mem ih jh)
    | mul_X p i ih =>
      rw [map_mul t, D.leibniz, smul_eq_mul, smul_eq_mul, map_add]
      simp only [map_mul]
      convert K.sub_mem (K.mul_mem_left (g (t (X i))) ih)
        (Ideal.mul_mem_mul (hz (t (X i))) (Ideal.mem_map_of_mem g (ht p))) using 1
      all_goals try with_reducible_and_instances rfl
      rw [he i, map_sub, map_sub]
      ring
  have both (p) (hp : p ∈ J * J) : g p ∈ K ∧ g (D p) ∈ K := by
    refine Submodule.mul_induction_on hp (fun x hx y hy => ?_) (fun _ _ h k => ?_)
    · have hx' := Ideal.mem_map_of_mem g hx
      have hy' := Ideal.mem_map_of_mem g hy
      rw [D.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul]
      exact ⟨Ideal.mul_mem_mul (hle hx') hy', add_mem
        (mul_comm (g (D y)) (g x) ▸ Ideal.mul_mem_mul (hz y) hx')
        (mul_comm (g (D x)) (g y) ▸ Ideal.mul_mem_mul (hz x) hy')⟩
    · rw [map_add, map_add, map_add]
      exact ⟨add_mem h.1 k.1, add_mem h.2 k.2⟩
  apply Ideal.map_le_iff_le_comap.mpr
  intro p hp
  obtain ⟨h1, h2⟩ := both _ (ht' p hp)
  have h := K.sub_mem h1 (K.add_mem (err p) h2)
  rwa [sub_add_cancel, sub_sub_cancel] at h

private theorem smooth_aux [HenselianRing A I] [Algebra A S] [Algebra.Smooth A S]
    (f : S →ₐ[A] A ⧸ I) :
    ∃ g : S →ₐ[A] A, ∀ y, Ideal.Quotient.mk I (g y) = f y := by
  obtain ⟨n, π, sur, fg⟩ := (Algebra.FinitePresentation.out (R:=A) (A:=S))
  let J := RingHom.ker π
  choose a ha using fun i => Ideal.Quotient.mk_surjective (f (π (X i)))
  have ea (p) : Ideal.Quotient.mk I (aeval a p) = f (π p) := by
    have : (Ideal.Quotient.mkₐ A I).comp (aeval a) = f.comp π := by
      ext i; rw [AlgHom.comp_apply, aeval_X]; exact ha i
    exact DFunLike.congr_fun this p
  obtain ⟨t, ht, ht'⟩ := infinitesimal π sur
  obtain ⟨D, hz, hd⟩ := euler a
  let H := fun i => t (X i) - D (t (X i))
  have hH (i) : a i - aeval a (H i) ∈ I := by
    rw [← Ideal.Quotient.eq, map_sub, hz, sub_zero, ha, ea, ht]
  obtain ⟨g, hg, hg'⟩ := fixed I H a hH (fun i j => by
    dsimp only [H]; rw [map_sub, map_sub, hd, sub_self])
  have hle : J.map g ≤ I := Ideal.map_le_iff_le_comap.mpr fun p hp =>
    show g p ∈ I from Ideal.Quotient.eq_zero_iff_mem.mp (by
      rw [hg', ea, show π p = 0 from hp, map_zero])
  have h := correct I J g hle t (fun p => show π _ = 0 from by rw [map_sub, ht, sub_self])
    ht' D (fun p => Ideal.Quotient.eq_zero_iff_mem.mp (by rw [hg', hz, map_zero])) hg
  have bot : J.map g = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I _
    (Ideal.FG.map fg g.toRingHom) h HenselianRing.jac
  have hk : J ≤ RingHom.ker g := Ideal.map_le_iff_le_comap.mp bot.le
  refine ⟨π.liftOfSurjective sur g hk, fun y => ?_⟩
  obtain ⟨p, rfl⟩ := sur y
  erw [AlgHom.liftOfSurjective_apply, hg', ea]

open scoped TensorProduct in
/-- A point of a smooth affine scheme over a quotient of a Henselian pair lifts. -/
theorem smooth_lift [HenselianRing A I] [Algebra R A]
    [Algebra R S] [Algebra.Smooth R S] (f : S →ₐ[R] A ⧸ I) :
    ∃ g : S →ₐ[R] A, ∀ y, Ideal.Quotient.mk I (g y) = f y := by
  obtain ⟨g, h⟩ := smooth_aux I (Algebra.TensorProduct.lift
    (Algebra.ofId A (A ⧸ I)) f (fun _ _ => .all ..))
  refine ⟨(g.restrictScalars R).comp Algebra.TensorProduct.includeRight, fun y => ?_⟩
  simpa using h (1 ⊗ₜ[R] y)

end Smooth

open Polynomial

private theorem taylor2 (f : A[X]) (a : A) :
    ∃ q : A[X], ∀ x,
      f.eval (x+a) = f.eval a + x * (derivative f).eval a + x^2 * q.eval x := by
  refine ⟨(taylor a f).divX.divX, fun x => ?_⟩
  have h := X_mul_divX_add (taylor a f)
  nth_rw 1 [← X_mul_divX_add (taylor a f).divX] at h
  rw [coeff_divX, taylor_coeff_one, taylor_coeff_zero] at h
  rw [← taylor_eval]
  conv => lhs; rw [← h]
  simp only [eval_add, eval_mul, eval_X, eval_C]
  ring

lemma of_fixed (hj : I ≤ Ideal.jacobson ⊥)
    (solve : ∀ c ∈ I, ∀ q : A[X], ∃ x ∈ I, x = c + x^2 * q.eval x) :
    HenselianRing A I := by
  refine ⟨hj, fun f _ a ha hd => ?_⟩
  have := isLocalHom_of_le_jacobson_bot I hj
  obtain ⟨b, hb⟩ := (isUnit_of_map_unit _ _ hd).exists_right_inv
  obtain ⟨q, hq⟩ := taylor2 f a
  obtain ⟨x, hx, e⟩ := solve _ (I.mul_mem_left (-b) ha) (C (-b) * q)
  rw [eval_mul, eval_C] at e
  refine ⟨x+a, ?_, by rwa [add_sub_cancel_right]⟩
  rw [IsRoot.def, hq]
  linear_combination (derivative f).eval a * e - (f.eval a + x^2 * q.eval x) * hb

end OAI.RingTheory.HenselianPair
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_DegreeFiltration
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer

namespace Charge
noncomputable section

variable {R : Type*} [CommRing R] {c : Charge R} {m n : ℕ} {x y : R}

lemma ok.pow (hx : c.ok m x) (n : ℕ) : c.ok (m*n) (x^n) := by
  induction n with
  | zero => simpa using c.one
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ]
    exact ih.mul hx

lemma prod {ι : Type*} {s : Finset ι} {f : ι → R} {d : ι → ℕ}
    (h : ∀ i ∈ s, c.ok (d i) (f i)) : c.ok (∑ i ∈ s, d i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty]; exact c.one
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self ..)).mul <| ih fun i hi => h i (Finset.mem_insert_of_mem hi)

section

open Polynomial

lemma ok.poly_C (hx : c.ok n x) {a : ℕ} : (c.poly a).ok n (C x) := by
  rw [← monomial_zero_left]
  exact poly_monomial _ (hx.mono (by omega))

end

/-! ### Witt filtration -/

end
end Charge
end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_GrowthBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic lemmas for the growth API
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer

open Filter MvPolynomial

namespace ExtensionDatum
variable {k : Type} [Field k] {U : UltraDatum k} {G : Type} [Field G] [Algebra k G]
  (E : ExtensionDatum U G)


variable {E} {A A' : Subalgebra k G} {T T' : U.I → ℕ} {S S' : ∀ i, Set (E.G' i)}


/-- Finitely many cost bounds admit simultaneous witnesses, even at different scales. -/
theorem CostAll.uniform {J : Type*} [Finite J] {T : J → U.I → ℕ} {S : J → ∀ i, Set (E.G' i)}
    (h : ∀ j, E.CostAll A (T j) (S j)) :
    ∃ s : Finset G, ↑s ⊆ (A : Set G) ∧
      ∃ C : ℕ, ∀ᶠ i in U.u, ∀ j, ∀ x ∈ S j i, x ∈ E.box s i ^ (C * T j i) := by
  classical
  cases nonempty_fintype J
  choose s hs C h using h
  refine ⟨Finset.univ.biUnion s, ?_, Finset.univ.sup C, eventually_all.mpr fun j => ?_⟩
  · intro x hx
    obtain ⟨j, _, hx⟩ := Finset.mem_biUnion.mp hx
    exact hs j hx
  · filter_upwards [h j] with i hi x hx
    apply E.box_pow_mono _ _ _ (hi x hx)
    · intro y hy; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hy⟩
    · exact Nat.mul_le_mul_right _ (Finset.le_sup (Finset.mem_univ _))


end ExtensionDatum
end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_QuantitativeShift
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.QuantitativeShift

variable {B : Type} [CommRing B]

/-! ## A smooth ring in the target field -/

section SmoothModel

open Algebra
variable {R F : Type} [CommRing R] [IsDomain R] [CharZero R] [IsNoetherianRing R]
  [Field F] [Algebra R F]

private lemma away (R A : Type) [CommRing R] [IsDomain R] [CharZero R] [IsNoetherianRing R]
    [CommRing A] [IsDomain A] [Algebra R A] [FiniteType R A] [FaithfulSMul R A] :
    ∃ f : A, f ≠ 0 ∧ Smooth R (Localization.Away f) := by
  have : FinitePresentation R A := FinitePresentation.of_finiteType.mp inferInstance
  have : IsSmoothAt R (⊥ : Ideal A) := by
    unfold IsSmoothAt Localization.AtPrime
    rw [Ideal.primeCompl_bot]
    have := EssFiniteType.comp R A (FractionRing A)
    let := FractionRing.liftAlgebra R (FractionRing A)
    have := EssFiniteType.of_comp R (FractionRing R) (FractionRing A)
    have : FormallySmooth (FractionRing R) (FractionRing A) := .of_perfectField
    have : FormallySmooth R (FractionRing R) := .of_isLocalization (nonZeroDivisors R)
    exact FormallySmooth.comp R (FractionRing R) (FractionRing A)
  exact IsSmoothAt.exists_notMem_smooth R (⊥ : Ideal A)

private lemma smooth_ring (hinj : Function.Injective (algebraMap R F)) (S : Finset F) :
    ∃ T : Subalgebra R F, (S : Set F) ⊆ T ∧ Smooth R T := by
  let A := adjoin R (S : Set F)
  have : FiniteType R A := A.fg_iff_finiteType.mp ⟨S, rfl⟩
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective ..).mpr fun _ _ e =>
    hinj (congrArg A.val e)
  obtain ⟨f, hf, sm⟩ := away R A
  have h (y : Submonoid.powers f) : IsUnit (A.val y) := by
    obtain ⟨_, n, rfl⟩ := y
    exact isUnit_iff_ne_zero.mpr fun e => pow_ne_zero n hf (Subtype.ext e)
  let g : Localization.Away f →ₐ[R] F := IsLocalization.liftAlgHom h
  have hg (x : A) : g (algebraMap A _ x) = A.val x := IsLocalization.lift_eq h x
  have inj : Function.Injective g := (IsLocalization.lift_injective_iff h).mpr fun x y =>
    ⟨fun e => (hg x).symm.trans ((congrArg g e).trans (hg y)), fun e => congrArg _ (Subtype.ext e)⟩
  exact ⟨g.range, fun _ hx => ⟨_, hg ⟨_, subset_adjoin hx⟩⟩,
    Smooth.of_equiv (AlgEquiv.ofInjective g inj)⟩

end SmoothModel

/-! ## The solvability property -/

variable {A : Subring B} {τ : B}

private lemma Solves.unit (h : Solves A τ) {a : B} (ha : a ∈ A) :
    ∃ z ∈ A, (1 + τ * a) * z = 1 := by
  obtain ⟨z, hz, eq⟩ := h Unit (fun _ => 1) (fun _ => -a) (fun _ => neg_mem ha)
  simp only [Fintype.sum_unique, pow_one] at eq
  exact ⟨z, hz, by linear_combination eq⟩

open Polynomial in
private lemma Solves.poly (h : Solves A τ) (ht : τ ∈ A) (p : Polynomial A) :
    ∃ z, z = 1 + (⟨τ, ht⟩ : A) * p.eval z := by
  obtain ⟨z, hz, eq⟩ := h p.support Subtype.val (fun i => p.coeff i) (fun _ => Subtype.prop _)
  refine ⟨⟨z, hz⟩, (show Function.Injective A.subtype from Subtype.val_injective) ?_⟩
  change z = A.subtype _
  rw [eval_eq_sum, Polynomial.sum, ← Finset.sum_attach, map_add, map_mul, map_sum]
  exact eq

open Polynomial in
private lemma Solves.hen (t : A) (h : Solves A t) :
    HenselianRing A (Ideal.span ({t} : Set A)) := by
  apply OAI.RingTheory.HenselianPair.of_fixed
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_jacobson_bot]
    intro y
    obtain ⟨z, hz, eq⟩ := h.unit y.property
    rw [add_comm, isUnit_iff_exists_inv]
    exact ⟨⟨z, hz⟩, Subtype.ext eq⟩
  intro c hc q
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hc
  obtain ⟨z, eq⟩ := h.poly t.property (C a * X^2 * q.comp (C (t * a) * X))
  rw [eval_mul, eval_mul, eval_C, eval_pow, eval_X, eval_comp, eval_mul, eval_C, eval_X,
    Subtype.coe_eta] at eq
  refine ⟨t * a * z, Ideal.mul_mem_right _ _ hc, ?_⟩
  linear_combination t * a * eq

-- We may enlarge A if we shrink τ by the same factor that clears
-- denominators for the larger ring.
private lemma Solves.enlarge (h : Solves A τ) (C : Subring B) (hC : A ≤ C)
    (b : B) (hb : ∀ x ∈ C, b * x ∈ A) : Solves C (τ * b) := by
  intro ι _ d c hc
  obtain ⟨z, hz, eq⟩ := h ι d (fun i => b * c i) (fun i => hb _ (hc i))
  refine ⟨z, hC hz, ?_⟩
  rw [mul_assoc, Finset.mul_sum]
  simpa only [mul_assoc] using eq

-- Restricted product.
open Filter

section Restricted

variable {ι : Type} (l : Filter ι)
variable {D : ι → Type} [∀ i, CommRing (D i)] (A : ∀ i, Subring (D i))

private lemma solves_restricted (t : ∀ i, D i) (h : ∀ i, Solves (A i) (t i))
    (h' : ∀ i, Solves ⊤ (t i)) : Solves (restricted l A) t := by
  intro σ _ d c hc
  let good (i : ι) := ∀ j, c j i ∈ A i
  have ex (i : ι) :
      ∃ z, (good i → z ∈ A i) ∧ z = 1 + t i * ∑ j, c j i * z ^ d j := by
    by_cases hi : good i
    · obtain ⟨z, hz, eq⟩ := h i σ d _ hi
      exact ⟨z, fun _ => hz, eq⟩
    obtain ⟨z, -, eq⟩ := h' i σ d (fun j => c j i) (fun _ => trivial)
    exact ⟨z, (hi · |>.elim), eq⟩
  choose z hz eq using ex
  have e : ∀ᶠ i in l, good i := eventually_all.mpr hc
  refine ⟨z, e.mono hz, funext fun i => ?_⟩
  simp only [Pi.add_apply, Pi.one_apply, Pi.mul_apply, Finset.sum_apply, Pi.pow_apply]
  exact eq i

end Restricted

-- The easy enlargement trick: clearing the image of φ clears all
-- the subring generated over A.
private lemma clears {R : Type} [CommRing R] (φ : R →+* B) (b : B)
    (h : ∀ x, b * φ x ∈ A) :
    ∃ C : Subring B, A ≤ C ∧ (∀ x, φ x ∈ C) ∧ ∀ x ∈ C, b * x ∈ A := by
  let C := Algebra.adjoin A (Set.range φ)
  refine ⟨C.toSubring, fun x hx => C.algebraMap_mem ⟨_, hx⟩,
    fun x => Algebra.subset_adjoin (Set.mem_range_self _), fun x hx => ?_⟩
  change x ∈ (Algebra.adjoin A _).toSubmodule at hx
  rw [Algebra.adjoin_eq_span] at hx
  induction hx using Submodule.span_induction with
  | zero => rw [mul_zero]; exact zero_mem _
  | add _ _ _ _ ih jh => rw [mul_add]; exact add_mem ih jh
  | smul a x _ ih => rw [mul_smul_comm]; exact mul_mem a.property ih
  | mem x hx =>
    obtain ⟨y, rfl⟩ : x ∈ φ.range :=
      (Submonoid.closure_le.mpr (show Set.range φ ⊆ φ.range.toSubmonoid from le_rfl)) hx
    exact h y

/-! ## From denominator control everywhere to finite tests -/

variable {k R I : Type} [Field k] [CommRing R] [Algebra k R]

attribute [local instance] Payload.inst

private lemma compact (t : I → R) {S : Set R} (hS : S.Finite)
    (h : ∀ P : Payload R I, (∀ x, P.b * P.φ x ∈ P.A) → P.Moves k t Set.univ) :
    ∃ D : Finset R, ∀ P : Payload R I, Solves ⊤ P.τ →
      (∀ x ∈ D, P.b * P.φ x ∈ P.A) → P.Moves k t S := by
  classical
  by_contra! hc
  choose P solve clear bad using hc
  let Q : Payload R I :=
    { B := ∀ D, (P D).B
      A := restricted atTop (fun D => (P D).A)
      τ := fun D => (P D).τ
      b := fun D => (P D).b
      δ := fun i D => (P D).δ i
      φ := RingHom.pi fun D => (P D).φ
      hτ := .of_forall fun D => (P D).hτ
      hb := .of_forall fun D => (P D).hb
      hδ := fun i => .of_forall fun D => (P D).hδ i
      solve := solves_restricted _ _ _ (fun D => (P D).solve) solve }
  have hclear (x : R) : Q.b * Q.φ x ∈ Q.A :=
    (eventually_ge_atTop ({x} : Finset R)).mono fun D hD => clear D x (hD (by simp))
  obtain ⟨ψ, scal, coord, close⟩ := h Q hclear
  choose a ha eq using fun x => close x (Set.mem_univ _)
  have : ∀ᶠ D in atTop, ∀ x ∈ S, a x D ∈ (P D).A :=
    (eventually_all_finite hS).mpr fun x _ => ha x
  obtain ⟨D, hD⟩ := this.exists
  let e := Pi.evalRingHom (fun D => (P D).B) D
  exact bad D ⟨e.comp ψ, fun c => congrArg e (scal c), fun i => congrArg e (coord i),
    fun x hx => ⟨_, hD x hx, congrArg e (eq x)⟩⟩

/-! ## The actual shift in a Henselian setting -/

open MvPolynomial

private lemma move [Algebra (MvPolynomial I k) R]
    [IsScalarTower k (MvPolynomial I k) R] [Algebra.Smooth (MvPolynomial I k) R]
    (P : Payload R I) (clear : ∀ x, P.b * P.φ x ∈ P.A) :
    P.Moves k (algebraMap (MvPolynomial I k) R ∘ X) Set.univ := by
  obtain ⟨C', sub, hφ, clears⟩ := clears P.φ P.b clear
  let φ := P.φ.codRestrict C' hφ
  let e : C' := ⟨P.τ * P.b^2, sub (mul_mem P.hτ (pow_mem P.hb _))⟩
  let J := Ideal.span ({e} : Set C')
  have solve : Solves C' e := P.solve.enlarge _ sub _ (fun x hx => by
    rw [pow_two, mul_assoc]; exact mul_mem P.hb (clears x hx))

  -- Put the shifted scalars algebra structure on C'. Modulo J the
  -- old point respects it; thus it lifts to C'.
  let α := algebraMap (MvPolynomial I k) R
  let shift (i : I) : C' := φ (α (X i)) + e * ⟨P.δ i, sub (P.hδ i)⟩
  let β := eval₂Hom (φ.comp (α.comp C)) shift
  let := β.toAlgebra
  let q := Ideal.Quotient.mk J
  have he : q e = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have eq : (q.comp φ).comp α = q.comp β := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, β, eval₂Hom_C]
    · intro i
      simp only [RingHom.comp_apply, β, eval₂Hom_X', shift, map_add, map_mul,
        he, zero_mul, add_zero]
  let f : R →ₐ[MvPolynomial I k] (↥C' ⧸ J) :=
    { q.comp φ with commutes' := DFunLike.congr_fun eq }
  have : HenselianRing C' J := Solves.hen e solve
  obtain ⟨g, hg⟩ := OAI.RingTheory.HenselianPair.smooth_lift J f
  have map (x) : g (α x) = β x := g.commutes _
  refine ⟨C'.subtype.comp g.toRingHom, fun c => ?_, fun i => ?_, fun x _ => ?_⟩
  · rw [IsScalarTower.algebraMap_apply k (MvPolynomial I k)]
    have h : β (C c) = φ (α (C c)) := eval₂Hom_C ..
    exact congrArg C'.subtype ((map _).trans h)
  · have h : β (X i) = shift i := eval₂Hom_X' ..
    exact congrArg C'.subtype ((map _).trans h)
  · have : g x - φ x ∈ J := Ideal.Quotient.eq.mp (hg x)
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp this
    refine ⟨_, clears a a.property, ?_⟩
    rw [← sub_eq_iff_eq_add', ← mul_assoc, mul_assoc P.τ, ← pow_two]
    exact congrArg C'.subtype ha

variable {F : Type} [Field F] [Algebra k F]

private lemma package {t : I → F} {S : Finset F} (T : Subalgebra k F)
    (hS : (S : Set F) ⊆ T) (fg : T.FG) (coord : I → T) (hcoord : ∀ i, (coord i : F) = t i)
    (hm : ∀ P : Payload T I, (∀ x, P.b * P.φ x ∈ P.A) → P.Moves k coord Set.univ) :
    Nonempty (Test k t S) := by
  classical
  have fin : (T.val ⁻¹' (S : Set F)).Finite :=
    S.finite_toSet.preimage Subtype.val_injective.injOn
  obtain ⟨D, hD⟩ := compact coord fin hm
  obtain ⟨gen, hgen⟩ := fg
  refine ⟨⟨T, gen ∪ (S ∪ D.image T.val), ?_, fun _ hx =>
    Finset.mem_union_right _ (Finset.mem_union_left _ hx), coord, hcoord, ?_⟩⟩
  · rw [Finset.coe_union, Finset.coe_union, Finset.coe_image, Algebra.adjoin_union, hgen,
      sup_eq_left, Algebra.adjoin_le_iff]
    exact Set.union_subset hS (Set.image_subset_iff.mpr fun x _ => x.property)
  intro B _ A τ b δ φ ht hb hδ solve solves clears
  exact hD ⟨B, A, τ, b, δ, φ, ht, hb, hδ, solve⟩ solves
    (fun x hx => clears x (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hx))))

/-- Controlled shifts, with a fixed set of integrality tests. -/
theorem exists_test [CharZero k] [Finite I] {t : I → F}
    (hi : AlgebraicIndependent k t) (S : Finset F) : Nonempty (Test k t S) := by
  let := (aeval t : MvPolynomial I k →ₐ[k] F).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial I k) F :=
    IsScalarTower.of_algebraMap_eq (fun c => ((aeval t).commutes c).symm)
  have inj : Function.Injective (algebraMap (MvPolynomial I k) F) := hi
  obtain ⟨T, hS, sm⟩ := smooth_ring inj S
  have hm := move (k := k) (I := I) (R := T)
  refine package (T.restrictScalars k) hS ?_ (algebraMap (MvPolynomial I k) T ∘ X)
    (fun i => aeval_X t i) hm
  have ft : Algebra.FiniteType k T :=
    Algebra.FiniteType.trans (S := MvPolynomial I k) inferInstance inferInstance
  exact (Subalgebra.fg_iff_finiteType _).mpr ft

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.QuantitativeShift
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_Increments
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Moving the argument by a Witt increment

The one-parameter translation `move f a` is the polynomial f sampled at
`z + [t] a`, a polynomial in t and in the slots of z. We will use it with
coefficients in different ground rings.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
open OAI.NumberTheory.ABC.Witt

variable {σ k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
variable {p s : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private lemma cast_size (m : σ × Fin s →₀ ℕ) :
    (size p m : ℝ) = Finsupp.weight (wt p) m := by
  simp [size, wt, Finsupp.weight_apply, Finsupp.sum]

lemma deg_move {f : WP σ s k} {d : ℝ}
    (hf : Deg (wt p) d f) (a : σ → W p s k) (j : ℕ) :
    Deg (wt p) d ((move f a).coeff j) := by
  rw [move, Polynomial.finsetSum_coeff]
  refine Deg.sum fun m _ => ?_
  rw [Polynomial.coeff_monomial]
  split
  · apply Deg.smul
    exact (hf.invDeriv m).mono <| sub_le_self _ <| by rw [← cast_size]; positivity
  · exact Deg.zero

lemma eval₂_move (f : WP σ s k) (a : σ → W p s k) (z : σ → W p s R) (t : R) :
    Polynomial.eval₂ (waeval z).toRingHom t (move f a) =
      waeval (fun i => z i + W.teich t * W.map (algebraMap k R) (a i)) f := by
  rw [show (fun i => z i + W.teich t * W.map (algebraMap k R) (a i)) =
    z + fun i => W.teich t * W.map (algebraMap k R) (a i) from funext fun i => by rw [Pi.add_apply]]
  rw [move, Polynomial.eval₂_finsetSum, waeval_add]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    map_smul, Algebra.smul_def]
  simp only [waeval_monomial, map_one, one_mul,
    Finsupp.prod, W.slot_teich_mul, W.slot_map, mul_pow, Finset.prod_mul_distrib,
    ← pow_mul', Finset.prod_pow_eq_pow_sum, map_prod, map_pow, size,
    Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  ac_rfl

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_TaylorBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Taylor coefficient charge estimate (internal calculation)

We work with functions on an infinitesimal disk, i.e., truncated
polynomials with a charge bound that is allowed to grow linearly in
the truncation variable. Contraction by [Z] (Teichmüller of that
variable) can pay Witt charge. This will let us safely solve implicit
problems without a dependence on truncation order.

The estimate derives a charge bound for a Taylor coefficient of the
pilot, assuming bounds satisfied by the inputs and the certificate
identity on the disk.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer

open Polynomial OAI.NumberTheory.ABC.Witt

section
variable {k R : Type} [CommRing k] [CommRing R] {P : ℕ}

namespace Disk

lemma scalars [Algebra k R] (x : k) :
    embed (algebraMap k R x) = algebraMap k (Disk R P) x := by exact Eq.refl _

lemma nil : (Z : Disk R P) ^ P = 0 := by
  rw [Z, ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

lemma coeff_mk {f g : R[X]} (h : (mk f : Disk R P) = mk g)
    {i : ℕ} (hi : i < P) : f.coeff i = g.coeff i := by
  have := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
  exact sub_eq_zero.mp (by simpa using X_pow_dvd_iff.mp this i hi)

variable {c c' : Charge R} {a a' n : ℕ}

lemma ok_embed {x : R} (hx : c.ok n x) : (charge c a P).ok n (embed x) :=
  ⟨C x, rfl, hx.poly_C⟩

lemma ok_coeff {f : R[X]} (hf : (charge c a P).ok n (mk f)) {i : ℕ} (hi : i < P) :
    c.ok (n + a * i) (f.coeff i) := by
  obtain ⟨g, hg, ok⟩ := hf
  rw [← coeff_mk hg hi]
  exact ok i

lemma lowers {x : Disk R P} (hx : (charge c a P).ok (a * n) x) :
    (charge c a P).ok 0 (Z^n * x) := by
  obtain ⟨f, rfl, hf⟩ := hx
  refine ⟨X^n * f, by rw [map_mul, map_pow, Z], fun i => ?_⟩
  rw [coeff_X_pow_mul']
  split
  · next hi =>
    simpa only [← Nat.mul_add, Nat.add_sub_of_le hi, Nat.zero_add] using hf (i-n)
  · exact c.zero

variable {p s : ℕ} [Fact p.Prime]

lemma pays {x : W p s (Disk R P)} (hx : ((charge c a P).w p s).ok a x) :
    ((charge c a P).w p s).ok 0 (W.teich Z * x) := by
  intro j
  rw [Nat.zero_mul, W.slot_teich_mul]
  exact lowers (hx j)

lemma nil_teich : (W.teich Z : W p s (Disk R P)) ^ P = 0 := by
  rw [← map_pow, nil, map_zero]

lemma ok_Z : (charge c a P).ok 0 Z := by
  simpa only [pow_one, mul_one] using lowers (n := 1) ((charge c a P).one.mono (Nat.zero_le _))

variable [Algebra k R] {I : Type}

/-! ## Cancellation of the low-degree denominator cost -/

private lemma clearing {r : R} (hr : c.ok a r) (x : I → R)
    (w v : I → ℕ) (Q : MvPolynomial I k)
    (hc : ∀ y : k, c.ok 0 (algebraMap k R y))
    (hx : ∀ i, c.ok (a * (w i + v i)) (r ^ w i * x i))
    {H K : ℕ} (h : ∀ d ∈ Q.support, Finsupp.weight w d ≤ H ∧ Finsupp.weight v d ≤ K) :
    c.ok (a * (H + K)) (r ^ H * MvPolynomial.aeval x Q) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Charge.sum fun d hd => ?_
  obtain ⟨hw, hv⟩ := h d hd
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hw
  have cleq : r ^ Finsupp.weight w d * ∏ i ∈ d.support, x i ^ d i =
      ∏ i ∈ d.support, (r ^ w i * x i) ^ d i := by
    simp only [mul_pow, ← pow_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.mul_comm]
  rw [mul_left_comm, hl, pow_add, mul_comm _ (r^l), mul_assoc (r^l), cleq]
  refine ((hc _).mul ((hr.pow l).mul (Charge.prod (fun i _ => (hx i).pow (d i))))).mono ?_
  rw [zero_add]
  have sum : ∑ i ∈ d.support, a * (w i + v i) * d i =
      a * (Finsupp.weight w d + Finsupp.weight v d) := by
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [sum, ← Nat.mul_add]
  exact Nat.mul_le_mul_left a (by omega)

/-! ## Taylor coefficient -/

/-- Represent a shifted pilot evaluation by a polynomial
with known coefficients. -/
private lemma Taylor (r : R) (t : I → W p s R) (F : WP I s k) (δ : I → W p s k) :
    ∃ g : R[X],
      (mk g : Disk R P) = waeval (fun i => W.map embed (t i) +
        W.teich (Z * embed r) * W.map (algebraMap k _) (δ i)) F ∧
      ∀ e, g.coeff e = r^e * waeval t ((move F δ).coeff e) := by
  rw [← eval₂_move]
  let f : R →ₐ[k] Disk R P := { embed with commutes' := scalars }
  generalize move F δ = f'
  induction f' using Polynomial.induction_on' with
  | add _ _ ih jh =>
    obtain ⟨g, hg, cg⟩ := ih
    obtain ⟨h, hh, ch⟩ := jh
    exact ⟨g + h, by rw [map_add, hg, hh, eval₂_add], fun e =>
      by rw [coeff_add, coeff_add, map_add, mul_add, cg, ch]⟩
  | monomial n y =>
    refine ⟨monomial n (r^n * waeval t y), ?_, fun e => ?_⟩
    · rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, eval₂_monomial]
      change f _ * Z ^ n = waeval (fun i => W.map f (t i)) y * (Z * f r) ^ n
      rw [map_mul, map_pow, algHom_waeval, mul_pow]
      ac_rfl
    · rw [coeff_monomial, coeff_monomial]
      split
      · subst e; rfl
      · rw [map_zero, mul_zero]

variable [NeZero s]

/-- The internal estimate.

The certificate's data is the pilot F, its expression Q, and degree
bounds. P is the scale at this characteristic. We'll use the `e`-th
Taylor coefficient, for some e < P, in direction δ.

On the disk, we have the translated identity with Witt inputs:
t' shifted pilot coordinates, y base inputs, g log inputs, J Jacobian.
b is the charge-clearing Witt vector. u adjusts the Jacobian for
the shift. r and j are respective base terms of b and the adjusted
Jacobian; they don't involve the disk variable.

Charge hypotheses are that u, b, the b-cleared y inputs and the g
inputs have bounded charge. The conclusion is charge O(P) for the
Taylor coefficient, after the Jacobian power and allowance for losses. -/
theorem estimate {S : Type} {E q L K e : ℕ}
    (hL : 0 < L) (hq : 2 * E ≤ q) (he : e < P)
    (hc : ∀ x : k, c.ok 0 (algebraMap k R x))
    {F : WP I s k} {δ : I → W p s k}
    {Q : MvPolynomial (S ⊕ I × Fin s) k}
    (cost : ∀ d ∈ Q.support,
      (L*2) * Finsupp.weight (Sum.elim (fun _ => 1) (fun _ => 0)) d ≤ L*q * P ∧
      Finsupp.weight (Sum.elim (fun _ => 0) (fun i => p ^ i.2.val)) d ≤ K*P)
    {r j : R} {t : I → W p s R}
    {b u J : W p s (Disk R P)} {t' : I → W p s (Disk R P)}
    {y : S → W p s (Disk R P)} {g : I → W p s (Disk R P)}
    (hr : W.base b = embed r) (hj : W.base (u * J) = embed j)
    (ht : ∀ i, t' i = W.map embed (t i) + W.teich Z * W.teich (W.base b)^E *
      W.map (algebraMap k _) (δ i))
    (hb : ((charge c a P).w p s).ok a b)
    (hu : ((charge c a P).w p s).ok a u)
    (hy : ∀ i, ((charge c a P).w p s).ok a (b * y i))
    (hg : ∀ i, ((charge c a P).w p s).ok a (g i))
    (idn : W.base J ^ (L*q * P) * waeval t' F =
      MvPolynomial.aeval (Sum.elim (fun i => W.base (y i))
        (fun i => (g i.1).slot i.2)) Q) :
    c.ok ((a * (L*q + (q + K) + 1)) * P)
      ((j^L * r) ^ (q * P) * waeval t ((move F δ).coeff e)) := by
  -- Spend H on clearing Q; the remaining loss pays for translation.
  have hpaid : 2 * (E * e) ≤ q * P := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul hq he.le
  obtain ⟨H, pay⟩ := Nat.exists_eq_add_of_le' (show E * e ≤ q * P by omega)

  let x := Sum.elim (fun i => W.base (y i)) (fun i : I × Fin s => (g i.1).slot i.2)
  let w : S ⊕ I × Fin s → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)
  let v : S ⊕ I × Fin s → ℕ := Sum.elim (fun _ => 0) (fun i => p ^ i.2.val)
  have base {y : W p s (Disk R P)} (h : ((charge c a P).w p s).ok a y) :
      (charge c a P).ok a (W.base y) := by simpa [W.base_apply] using h 0
  have bound : (charge c a P).ok (a * (H + K * P))
      (W.base b ^ H * MvPolynomial.aeval x Q) := by
    refine clearing (base hb) x w v Q (fun z => ?_) ?_ (fun d hd => ⟨?_, (cost d hd).2⟩)
    · rw [← scalars]
      exact ok_embed (hc _)
    · rintro (i | i)
      · simpa [x, w, v] using base (hy i)
      · simpa [x, w, v] using hg i.1 i.2
    · have h : 2 * Finsupp.weight w d ≤ q * P := by
        apply Nat.le_of_mul_le_mul_left _ hL
        rw [← Nat.mul_assoc, ← Nat.mul_assoc L q]
        exact (cost d hd).1
      omega

  -- Switch back to shifted pilot.
  dsimp only [x] at bound
  rw [← idn] at bound
  have high := ((base hu).pow (L*q * P)).mul bound
  rw [mul_left_comm (W.base u ^ _), ← mul_assoc _ (W.base J ^ _),
    ← mul_pow, ← map_mul, hj, hr] at high
  obtain ⟨G, hG, coeff⟩ := Taylor (P := P) (r^E) t F δ
  have rep : (mk G : Disk R P) = waeval t' F := by
    rw [funext ht]
    simpa only [map_mul, map_pow, hr] using hG
  let scale := r^H * j^(L*q * P)
  have scaled : (charge c a P).ok (a * (L*q * P) + a * (H + K*P))
      (mk (C scale * G)) := by
    rw [map_mul, rep]
    change (charge c a P).ok _ (embed scale * _)
    unfold scale
    rw [map_mul, map_pow, map_pow, mul_assoc (embed r ^ _)]
    exact high
  have low := ok_coeff scaled he
  rw [coeff_C_mul, coeff] at low
  have eq : scale * (r^E)^e = (j^L * r) ^ (q * P) := by
    rw [mul_pow, ← pow_mul j, ← Nat.mul_assoc]
    unfold scale
    rw [mul_comm (r ^ H), mul_assoc (j ^ _), ← pow_mul, ← pow_add, ← pay]
  rw [← mul_assoc scale, eq] at low
  refine low.mono ?_
  rw [← Nat.mul_add, ← Nat.mul_add, Nat.mul_assoc a]
  apply Nat.mul_le_mul_left
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, one_mul]
  omega

end Disk
end

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_GrowthRing
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The growth ring for translations

We work with truncated Witt vectors, disk variable Z truncated to
order P = p^m (so we can read Taylor coefficients below P).
Here we set up, inside the ultraproduct of the Witt rings, the
subring of Witt elements with coefficient growth O(p^j + n)
at slot j, degree n in Z. This is with respect to a chart ring R
in the source field. We refer to membership as integrality.
We prove a Henselian property at [Z] for both rings.

We also set up how the lift from Jets fits with this ring,
including log integrality.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Translation

open OAI.NumberTheory.ABC.Witt Filter MvPolynomial Jets
open scoped Disk

variable {k G : Type} [Field k] [Field G] [Algebra k G] {U : UltraDatum k}

section

variable (E : ExtensionDatum U G) (J : Type) (m : ℕ)

variable {R : Subalgebra k G}

lemma Budget.subset (b : Budget R) : (b.boxSet : Set G) ⊆ R := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hx
  exact y.property

lemma scalar_vcharge (b : Budget R) (i : U.I) (x : U.k' i) :
    (vcharge E J m b i).ok 0 (algebraMap (U.k' i) _ x) := by
  rw [IsScalarTower.algebraMap_apply (U.k' i) (E.G' i)]
  apply Charge.ok.mv_C
  change _ ∈ E.box b.boxSet i ^ 0
  rw [pow_zero]
  exact ⟨x, by simp [Algebra.smul_def]⟩

end

variable {J : Type} {E : ExtensionDatum U G} {m : ℕ} {R : Subalgebra k G}

lemma growth_iff {x : ∀ i, WittDisk E J m i} :
    Ultrafield.mk x ∈ growth R ↔
    ∀ᶠ b : Budget R in atTop, ∀ᶠ i in U.u, (wtCharge E J m b i).ok b.2 (x i) := by
  constructor
  · rintro ⟨y, hy, h⟩
    change HasBoundedGrowth R y at hy
    exact hy.mono fun _ g => (g.and (Ultrafield.mk_eq_mk.mp h)).mono fun _ hh =>
      by rw [← hh.2]; exact hh.1
  · exact fun h => ⟨x, h, rfl⟩

private lemma growth_rep {x : Ambient E J m} (hx : x ∈ growth R) :
    HasBoundedGrowth R x.rep :=
  growth_iff.mp (by rwa [Ultrafield.mk_rep])

lemma τ_mem : (τ : Ambient E J m) ∈ growth R :=
  growth_iff.mpr (.of_forall fun _ => .of_forall fun _ =>
    Disk.ok_Z.teich.mono (Nat.zero_le _))

lemma scalar_mem (δ : ∀ i, W (U.p i) (m+1) (U.k' i)) :
    Ultrafield.mk (fun i => W.map (algebraMap (U.k' i) (D E J m i)) (δ i)) ∈ growth R := by
  refine growth_iff.mpr (.of_forall fun b => .of_forall fun i j => ?_)
  rw [W.slot_map, ← Disk.scalars (R := Vel E J (m+1) i) ((δ i).slot j)]
  exact (Disk.ok_embed (scalar_vcharge E J m b i _)).mono (Nat.zero_le _)

/-! ## Henselian property by internal iteration -/

/-- In one component, finite iteration solves the equation by
nilpotence and preserves any subring containing all the coefficients
τ times c. -/
private lemma iterate {R ι : Type} [CommRing R] [Fintype ι] (t : R)
    (d : ι → ℕ) (c : ι → R) (h : IsNilpotent t) :
    ∃ z, (∀ S : Subring R, (∀ j, t * c j ∈ S) → z ∈ S) ∧
      z = 1 + t * ∑ j, c j * z ^ d j := by
  let f (z : R) := 1 + t * ∑ j, c j * z ^ d j
  have ex (n : ℕ) : ∃ z : R,
      (∀ S : Subring R, (∀ j, t * c j ∈ S) → z ∈ S) ∧
      t^n ∣ z - f z := by
    induction n with
    | zero => exact ⟨0, fun _ _ => zero_mem _, by simp⟩
    | succ n ih =>
      obtain ⟨z, hz, dvd⟩ := ih
      refine ⟨f z, fun S h => add_mem (one_mem _) ?_, ?_⟩
      · rw [Finset.mul_sum]
        exact sum_mem (fun j _ => by rw [← mul_assoc]; exact mul_mem (h _) (pow_mem (hz S h) _))
      · unfold f
        rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib, pow_succ']
        refine mul_dvd_mul_left _ (Finset.dvd_sum fun j _ => ?_)
        rw [← mul_sub]
        exact dvd_mul_of_dvd_right (dvd.trans (sub_dvd_pow_sub_pow ..)) _
  obtain ⟨n, hn⟩ := h
  obtain ⟨z, hz, dvd⟩ := ex n
  rw [hn, zero_dvd_iff, sub_eq_zero] at dvd
  exact ⟨z, hz, dvd⟩

private lemma solve {ι : Type} [Fintype ι] (d : ι → ℕ) (c : ι → Ambient E J m) :
    ∃ z,
      (∀ R : Subalgebra k G, (∀ j, c j ∈ growth R) → z ∈ growth R) ∧
      z = 1 + τ * ∑ j, c j * z ^ d j := by
  choose w good eq using fun i =>
    iterate (W.teich Disk.Z) d (fun j => (c j).rep i) ⟨_, Disk.nil_teich⟩
  refine ⟨Ultrafield.mk w, fun R h => growth_iff.mpr ?_, ?_⟩
  · filter_upwards [eventually_all.mpr (fun j => growth_rep (h j))] with b hb
    filter_upwards [eventually_all.mpr hb] with i hi
    have : (wtCharge E J m b i).ok 0 (w i) :=
      good i (wtCharge E J m b i).free (fun j => Disk.pays (hi j))
    exact this.mono (Nat.zero_le _)
  · have he : w = 1 + (fun _ => W.teich Disk.Z) * ∑ j, (c j).rep * w ^ d j :=
      funext fun i => by
        simp only [Pi.add_apply, Pi.one_apply, Pi.mul_apply, Finset.sum_apply, Pi.pow_apply]
        exact eq i
    simpa only [map_add, map_one, map_mul, map_sum, Ultrafield.mk_rep, map_pow, τ] using
      congrArg (Ultrafield.mk (u := U.u)) he

lemma solves_growth : QuantitativeShift.Solves (growth R) (τ : Ambient E J m) := by
  intro _ _ d c hc
  obtain ⟨z, hz, eq⟩ := solve d c
  exact ⟨z, hz R hc, eq⟩

lemma solves_top : QuantitativeShift.Solves ⊤ (τ : Ambient E J m) := by
  intro _ _ d c _
  obtain ⟨z, -, eq⟩ := solve d c
  exact ⟨z, trivial, eq⟩

/-! ## Teichmüller of base -/

lemma tb_mk (x : ∀ i, WittDisk E J m i) :
    tb (Ultrafield.mk x) = Ultrafield.mk (fun i => W.teich (W.base (x i))) :=
  Ultrafield.mk_eq_mk.mpr ((Ultrafield.eventually_rep_mk U.u x).mono fun i h =>
    by rw [h])

lemma tb_mul (x y : Ambient E J m) : tb (x * y) = tb x * tb y := by
  obtain ⟨x, rfl⟩ := Ultrafield.mk_surjective x
  obtain ⟨y, rfl⟩ := Ultrafield.mk_surjective y
  rw [← map_mul, tb_mk, tb_mk, tb_mk, ← map_mul]
  exact congrArg Ultrafield.mk (funext fun i => by rw [Pi.mul_apply, map_mul, map_mul]; rfl)

lemma tb_mem {x : Ambient E J m} (hx : x ∈ growth R) : tb x ∈ growth R :=
  growth_iff.mpr ((growth_rep hx).mono fun _ h => h.mono fun _ hi =>
    Charge.ok.teich (by simpa [W.base_apply] using hi 0))

private lemma tb_pow (x : Ambient E J m) : (tb x - x)^(m+1) = 0 := by
  obtain ⟨x, rfl⟩ := Ultrafield.mk_surjective x
  rw [tb_mk, ← map_sub, ← map_pow, Ultrafield.mk_eq_zero]
  refine .of_forall fun i => ?_
  rw [Pi.pow_apply, Pi.sub_apply]
  cases subsingleton_or_nontrivial (D E J m i) with
  | inl h =>
    exact W.ext (fun _ => Subsingleton.elim ..)
  | inr h =>
    have := charP_of_injective_ringHom (algebraMap (U.k' i) (D E J m i)).injective (U.p i)
    exact W.pow_s_eq_zero (by rw [map_sub, W.base_teich, sub_self])

/-- Inside growth, the Teichmüller of base to power 2(m+1) is divisible by
the square of the original vector. -/
lemma tb_div {x : Ambient E J m} (hx : x ∈ growth R) :
    ∃ z ∈ growth R, tb x ^ ((m+1)*2) = x^2 * z := by
  let a : growth R := ⟨x, hx⟩
  let b : growth R := ⟨tb x, tb_mem hx⟩
  have nil : (b - a)^(m+1) = 0 := Subtype.ext (tb_pow x)
  have dvd := sub_dvd_pow_sub_pow b (b - a) (m+1)
  rw [sub_sub_cancel, nil, sub_zero] at dvd
  obtain ⟨z, hz⟩ := dvd
  refine ⟨z^2, pow_mem z.property _, ?_⟩
  rw [pow_mul, ← mul_pow]
  exact congrArg (fun t => (t.val)^2) hz

/-! ## Jets inclusion -/

private lemma of_good {x : ∀ i, W (U.p i) (m+1) (Vel E J (m+1) i)}
    (hx : _root_.OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Jets.Good R x) :
    Ultrafield.mk (fun i => W.map Disk.embed (x i) : ∀ i, WittDisk E J m i) ∈ growth R := by
  classical
  unfold _root_.OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Jets.Good at hx
  obtain ⟨s, hs, d, hd⟩ := ExtensionDatum.CostAll.uniform hx
  let b : Budget R := ⟨s.subtype (· ∈ R), d⟩
  have sub : s ⊆ b.boxSet := fun y hy => Finset.mem_map.mpr
    ⟨⟨y, hs hy⟩, Finset.mem_subtype.mpr hy, rfl⟩
  apply growth_iff.mpr
  refine of_budget b (d := d) (hd.mono fun i hi j => ?_)
  rw [W.slot_map]
  refine Disk.ok_embed (fun e => ?_)
  exact E.box_pow_mono sub i le_rfl (hi j _ ⟨e, rfl⟩)

variable {B : Type} [Fintype J] {chart : B → Chart k G J}
variable {κ : k →+* Ultrafield U.u (fun i => W (U.p i) (m+1) (U.k' i))}
variable (H : Lifts E chart κ) (b : B)

lemma jet_eq (g : G) :
    jet H b g = Ultrafield.mk (fun i => W.map Disk.embed ((H.lift b g).rep i)) := by
  rw [jet, RingHom.comp_apply]
  conv_lhs => rw [← Ultrafield.mk_rep (H.lift b g)]
  rw [Ultrafield.map_mk]

lemma jet_base {g : G} {x : ∀ i, WittDisk E J m i} (hx : Ultrafield.mk x = jet H b g) :
    ∀ᶠ i in U.u, W.base (x i) = Disk.embed (C (E.red i g)) := by
  rw [jet_eq] at hx
  filter_upwards [Ultrafield.mk_eq_mk.mp hx, H.base b g] with i e₁ e₂
  rw [e₁, W.base_map, e₂]

lemma jet_mem {g : G} (hg : g ∈ (chart b).R) :
    jet H b g ∈ growth (chart b).R := by
  rw [jet_eq]
  exact of_good (H.good b g hg)

lemma jet_scalars (a : k) :
    jet H b (algebraMap k G a) =
      Ultrafield.map (fun i => W.map (algebraMap (U.k' i) (D E J m i))) (κ a) := by
  rw [jet_eq, ← Ultrafield.mk_rep (κ a), Ultrafield.map_mk]
  apply Ultrafield.mk_eq_mk.mpr
  filter_upwards [H.comm b a] with i h
  apply W.ext
  intro j
  rw [h, W.slot_map, W.slot_map, W.slot_map, Disk.scalars]

/-- Log integrality, embedding the bound for jets of monomials. -/
lemma jet_log {g g' : G} (h : g * g' = 1)
    (hg : ∃ u : G, u ≠ 0 ∧ u ∈ (chart b).R ∧ u⁻¹ ∈ (chart b).R ∧
      ∃ e : J → ℕ, g = u * ∏ j, (chart b).x j ^ e j) :
    tb (jet H b g') * jet H b g ∈ growth (chart b).R := by
  have red : ∀ᶠ i in U.u, (E.red i g)⁻¹ = E.red i g' := by
    rw [eq_inv_of_mul_eq_one_right h]
    refine (Ultrafield.mk_eq_mk (x := (fun i => E.red i g)⁻¹)).mp ?_
    rw [Ultrafield.mk_inv, E.mk_red, E.mk_red, map_inv₀]
  rw [jet_eq, jet_eq, tb_mk, ← map_mul]
  refine Set.mem_of_eq_of_mem ?_ (of_good (H.log b g hg))
  apply Ultrafield.mk_eq_mk.mpr
  filter_upwards [red, H.base b g'] with i hi hb
  rw [Pi.mul_apply, W.base_map, hb, map_mul, W.map_teich, hi]

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Translation
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_Translation
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer

open Filter MvPolynomial Module KaehlerDifferential OAI.NumberTheory.ABC.Witt Jets Translation
open scoped Disk

variable {k F G I A J B : Type} [Field k] [Field F] [Algebra k F]
  [Field G] [Algebra k G] [Fintype I] [DecidableEq I] [Fintype J]
  {X : TargetData k F I A} {S : Finset F} {v : Eval k F G}
  {U : UltraDatum k} {E : ExtensionDatum U G}
  {chart : B → Chart k G J} {L m q : ℕ}
  {κ : k →+* Ultrafield U.u (fun i => W (U.p i) (m+1) (U.k' i))}

/-! ## Shifting integrally -/

private lemma inside {T : QuantitativeShift.Test k X.t S} : (S : Set F) ⊆ T.R := by
  rw [← T.generates]
  exact Set.Subset.trans T.covers Algebra.subset_adjoin

/-- Lift the scaled shift, controlling integrality.
`y` records evaluations on the shifted jet (on T.R given by `ψ`).
`u` is to compensate for the change in Jacobian. -/
private lemma shift (T : QuantitativeShift.Test k X.t S) (hs : Covers X S) (hv : v.Good T.D)
    (H : Lifts E chart κ) (b : B) (M : Mark X T.D v (chart b))
    (δ : I → Ambient E J m) (hδ : ∀ i, δ i ∈ growth (chart b).R) :
    let r := jet H b M.r
    let before := jet H b ∘ v.g
    let integral := growth (chart b).R (E := E) (J := J) (m := m)
    ∃ (ψ : T.R →+* Ambient E J m) (y : F → Ambient E J m) (u : Ambient E J m),
      (∀ c, ψ (algebraMap k T.R c) =
        Ultrafield.map (fun i => W.map (algebraMap (U.k' i) (D E J m i))) (κ c)) ∧
      (∀ x : T.R, y x = ψ x) ∧
      (∀ i, y (X.t i) = before (X.t i) + τ * tb r ^ spend m * δ i) ∧
      u * y (X.jac M.a) = before (X.jac M.a) ∧
      u ∈ integral ∧
      (∀ x ∈ S, r * y x ∈ integral) ∧
      (∀ i, tb (y ((X.f M.a i)⁻¹)) * y (X.f M.a i) ∈ integral) := by
  classical
  intro r before A'
  have le : T.R ≤ v.R :=
    T.generates ▸ Algebra.adjoin_le_iff.mpr (fun x h => (hv x h).1)
  let ev := v.p.comp (Subalgebra.inclusion le)
  have agree (x : T.R) : v.g x = ev x := v.agree (Subalgebra.inclusion le x)
  let φ := (jet H b).comp ev.toRingHom
  have agree' (x : T.R) : before x = φ x := congrArg (jet H b) (agree x)
  have hr : r ∈ A' := jet_mem H b M.r_mem
  have clears (x : F) (hx : x ∈ T.D) : r * before x ∈ A' := by
    unfold r before
    rw [Function.comp_apply, ← map_mul]
    exact jet_mem H b (M.clears _ hx)

  obtain ⟨z, hz, eq⟩ := tb_div hr
  obtain ⟨ψ, scal, shifted, close⟩ :=
    T.shift A' τ r (fun i => z * δ i) φ τ_mem hr (fun i => mul_mem hz (hδ i))
      solves_growth solves_top (fun x hx => by rw [← agree']; exact clears x hx)
  let y (x : F) := if h : x ∈ T.R then ψ ⟨x, h⟩ else 0
  have agree_y (x : T.R) : y x = ψ x := dite_eq_left x.property
  have near (x : F) (hx : x ∈ S) : ∃ a ∈ A', y x = before x + r * a := by
    let x' : T.R := ⟨x, inside hx⟩
    obtain ⟨a, ha, he⟩ := close x' hx
    exact ⟨τ * a, mul_mem τ_mem ha, (agree_y x').trans (by rw [he, ← agree',
      ← mul_assoc r, mul_comm r τ])⟩

  -- For x, x' mutually inverse we control the ratio in either direction.
  have pair {x x' : F} (hx : x ∈ S) (hx' : x' ∈ S) (hp : x * x' = 1) :
      v.g x * v.g x' = 1 ∧
      (∃ a ∈ A', y x = a * before x) ∧
      (∃ a ∈ A', before x' = a * y x') := by
    let X : T.R := ⟨x, inside hx⟩
    let X' : T.R := ⟨x', inside hx'⟩
    have h : X * X' = 1 := Subtype.ext hp
    have g : v.g x * v.g x' = 1 := by
      change v.g X * v.g X' = _
      rw [agree, agree, ← map_mul, h, map_one]
    have g' : before x * before x' = 1 := by
      unfold before
      rw [Function.comp_apply, Function.comp_apply, ← map_mul, g, map_one]
    have hy : y x * y x' = 1 := by
      change y X * y X' = _
      rw [agree_y, agree_y, ← map_mul, h, map_one]
    have mem : before x' * y x ∈ A' := by
      obtain ⟨a, ha, e⟩ := near x hx
      rw [e, mul_add, mul_comm (before x') (before x), g', ← mul_assoc, mul_comm _ r]
      exact add_mem (one_mem _) (mul_mem (clears _ (T.covers hx')) ha)
    exact ⟨g, ⟨_, mem, by rw [mul_comm _ (before x), ← mul_assoc, g', one_mul]⟩,
      ⟨_, mem, by rw [mul_assoc, hy, mul_one]⟩⟩

  obtain ⟨u, hu, uj⟩ :=
    (pair (hs.jac_inv M.a) (hs.jac M.a) (inv_mul_cancel₀ (X.hne M.a))).2.2
  refine ⟨ψ, y, u, fun c => ?_, agree_y, fun i => ?_, uj.symm, hu, fun x hx => ?_, fun i => ?_⟩
  · rw [scal, ← jet_scalars H b]
    exact congrArg (jet H b) (ev.commutes c)
  · rw [← T.val_coord, agree_y, shifted, agree', spend, eq]
    simp only [mul_assoc]
  · obtain ⟨a, ha, e⟩ := near x hx
    rw [e, mul_add]
    exact add_mem (clears x (T.covers hx)) (mul_mem hr (mul_mem hr ha))
  · have hf := hs.chart M.a i
    have hi := hs.inv M.a i
    obtain ⟨g, ⟨a, ha, f⟩, -⟩ := pair hf hi (mul_inv_cancel₀ (X.hf M.a i))
    obtain ⟨a', ha', f'⟩ := (pair hi hf (inv_mul_cancel₀ (X.hf M.a i))).2.1
    rw [f, f', tb_mul, mul_mul_mul_comm]
    exact mul_mem (mul_mem (tb_mem ha') ha) (jet_log H b g (M.monomial i))

/-! ## Local cost bound for a moved pilot -/

/-- The charge estimate on one source chart. -/
private lemma local_cost
    (hL : 0 < L) (hq : 2 * spend m ≤ q)
    (cert : Certificate X S (L*2) m (L*q) U κ) (hs : Covers X S)
    (δ : ∀ i, I → W (U.p i) (m+1) (U.k' i))
    {e : U.I → ℕ} (he : ∀ᶠ i in U.u, e i < U.p i ^ m)
    (T : QuantitativeShift.Test k X.t S) (hv : v.Good T.D)
    (H : Lifts E chart κ) (b : B) (M : Mark X T.D v (chart b)) :
    let j := v.g (X.jac M.a)
    let t i n := (H.lift b (v.g (X.t n))).rep i
    let W' i := waeval (t i) ((move (cert.P i) (δ i)).coeff (e i))
    E.CostAll (chart b).R (fun i => U.p i ^ m) (fun i => Set.range (fun d =>
      E.red i (j^L * M.r) ^ (q * U.p i ^ m) * coeff d (W' i))) := by
  classical
  intro j t W'
  let r := (jet H b M.r).rep
  let dir (n : I) : Ambient E J m :=
    Ultrafield.mk fun i => W.map (algebraMap (U.k' i) _) (δ i n)
  obtain ⟨ψ, y, u, scal, agree, shifted, uj, hu, hy, log⟩ :=
    shift T hs hv H b M dir (fun n => scalar_mem _)
  let Y i x := (y x).rep i

  -- Choose a common budget using the integrality established in `shift`.
  let gloss i n := W.teich (W.base (Y i ((X.f M.a n)⁻¹))) * Y i (X.f M.a n)
  have mr : Ultrafield.mk r ∈ growth (chart b).R := by
    unfold r
    rw [Ultrafield.mk_rep]
    exact jet_mem H b M.r_mem
  have mu : Ultrafield.mk u.rep ∈ growth (chart b).R := by rwa [Ultrafield.mk_rep]
  have my (x : S) : Ultrafield.mk (r * (y x).rep) ∈ growth (chart b).R := by
    unfold r
    rw [map_mul, Ultrafield.mk_rep, Ultrafield.mk_rep]
    exact hy x x.property
  have mg (n : I) : Ultrafield.mk (fun i => gloss i n) ∈ growth (chart b).R := by
    have h := log n
    rw [← Ultrafield.mk_rep (y (X.f M.a n)), ← Ultrafield.mk_rep (y ((X.f M.a n)⁻¹)),
      tb_mk, ← map_mul] at h
    exact h
  obtain ⟨budget, br, bu, by', bg⟩ :=
    ((growth_iff.mp mr).and ((growth_iff.mp mu).and
      ((eventually_all.mpr fun x => growth_iff.mp (my x)).and
        (eventually_all.mpr fun n => growth_iff.mp (mg n))))).exists

  -- Read the shifted identity and coordinates on component disks.
  have identity := cert.identity _ Y T.R inside ψ scal
    (fun x => (Ultrafield.mk_rep _).trans (agree x))
  have rb := jet_base H b (x := r) (Ultrafield.mk_rep _)
  have jeq : Ultrafield.mk (u.rep * (y (X.jac M.a)).rep) = jet H b j := by
    rw [map_mul, Ultrafield.mk_rep, Ultrafield.mk_rep]
    exact uj
  have teq (n : I) : ∀ᶠ i in U.u, Y i (X.t n) =
      W.map Disk.embed (t i n) + W.teich Disk.Z * W.teich (W.base (r i)) ^ spend m *
        W.map (algebraMap (U.k' i) _) (δ i n) := by
    have h := shifted n
    unfold dir at h
    rw [← Ultrafield.mk_rep (jet H b M.r), tb_mk, Function.comp_apply, jet_eq, τ,
      ← map_pow, ← map_mul, ← map_mul, ← map_add, ← Ultrafield.mk_rep (y (X.t n))] at h
    exact Ultrafield.mk_eq_mk.mp h
  have red : ∀ᶠ i in U.u, E.red i (j ^ L * M.r) = E.red i j ^ L * E.red i M.r :=
    Ultrafield.mk_eq_mk.mp (show Ultrafield.mk (fun i => E.red i (j ^ L * M.r)) =
      Ultrafield.mk ((fun i => E.red i j)^L * fun i => E.red i M.r) by
        rw [map_mul, map_pow, E.mk_red, E.mk_red, E.mk_red, map_mul, map_pow])

  refine ⟨budget.boxSet, budget.subset, budget.2 * (L*q + (q + cert.C) + 1), ?_⟩
  filter_upwards [he, cert.cost, br, bu, eventually_all.mpr by', eventually_all.mpr bg,
    identity, rb, jet_base H b jeq, eventually_all.mpr teq, red]
    with i hi cost or' ou oy og idn hr hj ht hm
  have est := Disk.estimate hL hq hi (scalar_vcharge E J m budget i)
    (cost M.a) hr hj ht or' ou oy og (idn M.a)
  rintro _ ⟨d, rfl⟩
  dsimp only
  rw [hm, ← coeff_C_mul, map_pow, map_mul, map_pow]
  exact est d

/-! ## Global supply -/

/-- Keeping a polynomial nonzero on specialization.
The `Good` condition on its value asks that it and its inverse
be defined. -/
private lemma off (hi : AlgebraicIndependent k X.t) (P : MvPolynomial I k) (hp : P ≠ 0)
    (ht : ∀ i, X.t i ∈ v.R) (h : v.Good {aeval X.t P}) :
    aeval (v.g ∘ X.t) P ≠ 0 := by
  have hn : aeval X.t P ≠ 0 := fun e => hp (hi (e.trans (map_zero _).symm))
  let x : I → v.R := fun i => ⟨_, ht i⟩
  let y : v.R := ⟨(aeval X.t P)⁻¹, (h _ (Finset.mem_singleton_self _)).2⟩
  have prod : aeval x P * y = 1 := by
    have eq : v.R.val (aeval x P) = aeval X.t P :=
      DFunLike.congr_fun (comp_aeval x v.R.val) P
    apply Subtype.ext
    change v.R.val (aeval x P) * _ = _
    rw [eq]
    exact mul_inv_cancel₀ hn
  have prod' := congrArg v.p prod
  rw [map_mul, ← AlgHom.comp_apply, comp_aeval,
    show (fun i => v.p (x i)) = v.g ∘ X.t from funext fun i => (v.agree (x i)).symm, map_one]
    at prod'
  exact left_ne_zero_of_mul_eq_one prod'

/-- Choose a movement good for all charts in the sense needed:
we need nonvanishing only on one chart; then charge control holds on
every chart by `local_cost`. -/
private lemma supply_of_index [Nonempty B]
    (hL : 0 < L) (hq : 2 * spend m ≤ q)
    (cert : Certificate X S (L*2) m (L*q) U κ) (hs : Covers X S)
    (T : QuantitativeShift.Test k X.t S) (hv : v.Good T.D)
    (H : Lifts E chart κ) (wit : Witness H) (ind : E.Independent)
    (hx : aeval (v.g ∘ X.t) cert.index.q ≠ 0)
    (M : ∀ b, Mark X T.D v (chart b)) (basis : Basis J G Ω[G⁄k]) :
    Supply L (m*cert.C) basis chart M := by
  let b : B := Classical.ofNonempty
  let t := v.g ∘ X.t
  let z i n := (H.lift b (t n)).rep i
  have ex : ∀ᶠ i in U.u,
      ∃ (δ : I → W (U.p i) (m+1) (U.k' i)) (e : ℕ), e < U.p i ^ m ∧
        waeval (z i) ((move (cert.P i) δ).coeff e) ≠ 0 := by
    filter_upwards [cert.index.low, cert.index.avoids E ind t hx,
      eventually_all.mpr (fun n => H.base b (t n))] with i lo avoid base
    apply lo (z i)
    rw [show (fun n => W.base (z i n)) =
      algebraMap (E.G' i) _ ∘ (E.red i ∘ t) from funext base, aeval_algebraMap_apply]
    exact (map_ne_zero _).mpr avoid
  obtain ⟨g, hg, he⟩ := eventually_iff_exists_mem.mp ex
  choose! δ e bound nz using he

  let F' i := (move (cert.P i) (δ i)).coeff (e i)
  have deg : ∀ᶠ i in U.u, Deg (energy (U.p i)) (↑(m*cert.C * U.p i ^ m)) (F' i) := by
    filter_upwards [cert.degree] with i hi
    simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Nat.cast_mul, mul_assoc]
      using (deg_move hi (δ i) (e i)).to_energy
  let h b := v.g (X.jac (M b).a) ^ L * (M b).r
  have bound' := (eventually_mem_set.mpr hg).mono bound
  obtain ⟨s, hs⟩ := wit I t F' (m*cert.C) q (by unfold spend at hq; omega) h deg
    ⟨b, (eventually_mem_set.mpr hg).mono nz⟩
    (fun a => local_cost hL hq cert hs δ bound' T hv H a (M a)) basis
  refine ⟨s, fun T₀ => ?_⟩
  obtain ⟨T, hT, R, hR⟩ := hs T₀
  exact ⟨T, hT, _, inferInstance, R, hR⟩

/-- From the reduction, jet-symbol and certificate principles to
uniform cotangent tensor supply. -/
theorem transfer_s843_oai (red : ReductionPrinciple) (jets : Jets.Claim)
    (cert : TwistCertificateTheorem) : TransferTheorem := by
  intro k F I A _ _ _ _ _ _ _ _ _ _ _ X
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  have hi : AlgebraicIndependent k X.t :=
    OAI.NumberTheory.Transcendence.Fields.ai_iff_li_differential.mpr (by
      unfold Function.comp
      rw [← show (X.b : I → Ω[F⁄k]) = _ from funext X.hb]
      exact X.b.linearIndependent)
  obtain ⟨U, extension⟩ := red k
  obtain ⟨S, hs, h⟩ := cert X
  obtain ⟨T⟩ := QuantitativeShift.exists_test hi S
  refine ⟨T.D, fun L hL => ?_⟩
  obtain ⟨m, -, hm⟩ := h (L*2)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hm
  obtain ⟨κ, lift⟩ := jets.scalar U (m+1)
  obtain ⟨q, hq, ge⟩ : ∃ q, 2 * spend m ≤ q ∧ M ≤ L*q :=
    ⟨_, le_sup_right, le_trans le_sup_left (Nat.le_mul_of_pos_left _ hL)⟩
  obtain ⟨C⟩ := hM _ ge U κ
  -- The exception and degree bound are fixed before the source.
  refine ⟨{aeval X.t C.index.q}, m*C.C, ?_⟩
  intro G J B _ _ _ _ _ _ v hv hv' basis chart marks
  obtain ⟨E, ind, extraction⟩ := extension G
  obtain ⟨H, wit⟩ := jets.jets lift extraction chart
  exact supply_of_index hL hq C hs T hv H wit ind
    (off hi _ C.index.hq (fun i => (hv _ (T.covers (hs.pilot i))).1) hv') marks basis

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
end
end

theorem solution : type_of% @OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.transfer_s843_oai := @OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.transfer_s843_oai
