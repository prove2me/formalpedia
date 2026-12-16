-- Prove2me | solution 1 for OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.combine_s845
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T06:51:05.50295+00:00
-- url     : https://prove2.me/submissions/4d6246fb-a458-4fdd-8c7d-05b81c189dde

import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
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
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.PerfectPairing.Basic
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
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Filter.AtTopBot.Basic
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
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.Rat
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_fd.hex_64.Def_VojtaUnbounded
import Definitions.hex_01.hex_8b.Def_OAIQ845VU014

section
-- module Solutions.OAIQ845VU.ABC_ScaleBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic bounds for scale parameters
-/

section
namespace OAI.NumberTheory.ABC.Scale

variable (σ : Scale)

theorem S_gt_one : 1 < σ.S := lt_of_lt_of_le (by norm_num) σ.hS

theorem Cstar_pos : 0 < σ.Cstar := pow_pos σ.S_pos _
theorem rho_pos : 0 < σ.rho := one_div_pos.mpr (pow_pos σ.S_pos _)

theorem B_pos : 0 < σ.B := pow_pos σ.S_pos _

theorem gamma_pos : 0 < σ.gamma := σ.rho_pos
theorem a_pos : 0 < σ.a := one_div_pos.mpr (pow_pos σ.S_pos _)
theorem beta_pos : 0 < σ.beta := one_div_pos.mpr (pow_pos σ.S_pos _)
theorem lam_pos : 0 < σ.lam := one_div_pos.mpr (pow_pos σ.S_pos _)

end OAI.NumberTheory.ABC.Scale
end
end

section
-- module Solutions.OAIQ845VU.ABC_ScalePower
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparing powers at the master scale
-/

section
namespace OAI.NumberTheory.ABC
namespace Scale

theorem mul_power_le (σ : Scale) {c : ℝ} {a b : ℕ} (hc : c ≤ 10 ^ 10) (hab : a < b) :
    c * σ.S ^ a ≤ σ.S ^ b := by
  calc
    _ ≤ σ.S * σ.S ^ a := mul_le_mul_of_nonneg_right (hc.trans σ.hS)
      (pow_nonneg σ.S_pos.le _)
    _ = σ.S ^ (a+1) := by rw [pow_succ']
    _ ≤ σ.S ^ b := pow_le_pow_right₀ σ.S_gt_one.le hab

end Scale
end OAI.NumberTheory.ABC
end
end

section
-- module Solutions.OAIQ845VU.ABC_Assembly_Setup
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Making the advance choices
-/

section

namespace OAI.NumberTheory.ABC

open Real Filter

variable {σ : Scale}

namespace Assembly

private theorem rounded (c : ℝ) (hc : 0 < c) (L : ℕ) :
    ∀ᶠ T : ℕ in atTop,
      ∃ q : ℕ, L ≤ q ∧ q ≤ T ^ 2 ∧ c * q ≤ T ∧ (T : ℝ) ≤ 2 * c * q := by
  have hu : Tendsto (fun T : ℕ => (T : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hv : Tendsto (fun T : ℕ => (T : ℝ) / (2*c)) atTop atTop :=
    hu.atTop_div_const (by positivity)
  filter_upwards [hv.eventually (eventually_ge_atTop (L : ℝ)),
    hv.eventually (eventually_ge_atTop 1),
    hu.eventually (eventually_ge_atTop (1 / c))] with T hL h1 hc'
  set x := (T : ℝ) / (2*c)
  have h : (⌈x⌉₊ : ℝ) ≤ (T : ℝ) / c := by
    calc
      _ ≤ x + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ x + x := by gcongr
      _ = _ := by dsimp [x]; field_simp <;> ring
  refine ⟨⌈x⌉₊, ?_, ?_, by rwa [mul_comm, ← le_div_iff₀ hc], ?_⟩
  · exact_mod_cast hL.trans (Nat.le_ceil x)
  · have hh : (T : ℝ) / c ≤ T ^ 2 := by
      rw [div_eq_mul_one_div, pow_two]
      exact mul_le_mul_of_nonneg_left hc' (by positivity)
    exact_mod_cast h.trans hh
  · rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (Nat.le_ceil x)

/-- Choose a suitable multiplicity `q`, from any cofinal tail. -/
theorem eventually_fit (σ : Scale) {p : ℕ → Prop} (h : ∀ᶠ q in atTop, p q) :
    ∀ᶠ T in atTop, ∃ q, Fits σ T q ∧ p q := by
  obtain ⟨L,hL⟩ := eventually_atTop.1 ((eventually_ge_atTop 2).and h)
  filter_upwards [rounded (σ.gamma * σ.n) (mul_pos σ.gamma_pos (Nat.cast_pos.mpr σ.n_pos))
    L] with T hT
  obtain ⟨q,hq,hle,hlo,hhi⟩ := hT
  rw [← mul_assoc 2 σ.gamma] at hhi
  exact ⟨q, ⟨(hL q hq).1, hle, hlo, hhi⟩, (hL q hq).2⟩

end Assembly
end OAI.NumberTheory.ABC
end
end

section
-- module Solutions.OAIQ845VU.ABC_Assembly_Estimates
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.ABC

open Real

variable {σ : Scale}

namespace Scale

/-- Aperture at most one quarter. -/
theorem a_le (σ : Scale) : σ.a ≤ 1 / 4 := by
  apply one_div_le_one_div_of_le (by norm_num)
  exact (le_trans (by norm_num) σ.hS).trans
    (le_self_pow₀ σ.S_gt_one.le (by decide))

theorem inv_a (σ : Scale) : 1 / σ.a = σ.S ^ 7 := by
  simp [a]

end Scale

end OAI.NumberTheory.ABC
end
end

section
-- module Solutions.OAIQ845VU.Unitriangular_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Unitriangular matrices

An upper unitriangular matrix is determined by its entries strictly above the diagonal.
We construct the group law by decomposing a matrix into a leading principal block and
the last column. We also describe change of scalars, dilation and block sums.
-/

section

noncomputable section

namespace OAI.LinearAlgebra

namespace Unitriangular

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] {m n k : ℕ}

section Map

theorem map_comp (g : S →+* T) (f : R →+* S) (x : Unitriangular n R) :
    map (g.comp f) x = map g (map f x) := rfl

theorem map_surjective {f : R →+* S} (hf : Function.Surjective f) :
    Function.Surjective (map (n := n) f) := by
  intro y
  choose u hu using fun ij => hf (upperEquiv y ij)
  refine ⟨ofUpper u, ext_lt fun i j h => ?_⟩
  rw [map_apply, ofUpper_apply u h, hu, upperEquiv_apply]

end Map

end Unitriangular

end OAI.LinearAlgebra
end
end
end

section
-- module Solutions.OAIQ845VU.ABC_Decoder_Root
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Decoder.entry_map _root_.OAI.NumberTheory.ABC.Decoder.entry_ofEntry _root_.OAI.NumberTheory.ABC.Decoder.entry_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Steps and root decompositions
-/

section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

namespace Root

variable {s : ℕ}

theorem card_le (s : ℕ) : Fintype.card (Root s) ≤ s^2 := by
  let f (r : Root s) : Fin s × Fin s :=
    (⟨r.i, by have := r.lt; omega⟩, ⟨r.j.val - 1, by have := r.lt; omega⟩)
  have hf : Function.Injective f := by
    intro r t h
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at h
    exact Root.ext (Fin.ext h.1) (Fin.ext (by have := r.lt; have := t.lt; omega))
  simpa [pow_two] using Fintype.card_le_of_injective _ hf

end Root

end OAI.NumberTheory.ABC.Decoder
end
end
end

section
-- module Solutions.OAIQ845VU.ABC_Decoder_Group
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Shape.jump_top
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Root-entry calculations

Multiplication law, elementary transvections and central translations.
-/

section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

open OAI.LinearAlgebra

variable {s : ℕ} {R S : Type*} [CommRing R] [CommRing S]

theorem entry_ext {g h : G s R} (hgh : ∀ r, entry g r = entry h r) : g = h :=
  Unitriangular.ext_lt fun i j hij => hgh ⟨i,j,hij⟩

@[simp] theorem ofEntry_entry (g : G s R) : G.ofEntry (entry g) = g :=
  entry_ext fun _ => entry_ofEntry ..

theorem entry_mul (g h : G s R) (r : Root s) :
    entry (g * h) r = entry g r + entry h r +
      ∑ k, entry g (r.left k) * entry h (r.right k) := by
  let f (k : Fin (s+1)) := g r.i k * h k r.j
  change ∑ k, f k = g r.i r.j + h r.i r.j + ∑ k : r.Mid, f k.val
  have heq (k) : f k =
      (if r.j = k then g r.i r.j else 0) + (if r.i = k then h r.i r.j else 0) +
      (if r.i < k ∧ k < r.j then f k else 0) := by
    by_cases hkj : r.j = k
    · subst k
      simp [f, r.lt.ne]
    by_cases hik : r.i = k
    · subst k
      simp [f, r.lt.ne']
    rw [ite_eq_right hkj, ite_eq_right hik, add_zero, zero_add]
    split
    · rfl
    · rcases lt_or_gt_of_ne hik with hi|hi
      · have hj : r.j < k := by omega
        simp only [f, h.below_diag_zero hj, mul_zero]
      · simp only [f, g.below_diag_zero hi, zero_mul]
  rw [Fintype.sum_congr _ _ heq, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

namespace Root

theorem mat_elem (r : Root s) (x : R) :
    (r.elem x).toMatrix = Matrix.transvection r.i r.j x := rfl

theorem entry_elem (r : Root s) (x : R) (t : Root s) :
    entry (r.elem x) t = if r = t then x else 0 := by
  rw [entry, mat_elem, Matrix.transvection, Matrix.add_apply,
    Matrix.one_apply_ne t.lt.ne, zero_add, Matrix.single_apply]
  simp only [Root.ext_iff]

@[simp] theorem elem_zero (r : Root s) : r.elem (0:R) = 1 := by
  apply Unitriangular.toMatrix_injective
  rw [mat_elem, Unitriangular.toMatrix_one, Matrix.transvection_zero]

theorem elem_add (r : Root s) (x y : R) : r.elem (x+y) = r.elem x * r.elem y :=
  Unitriangular.toMatrix_injective (Matrix.transvection_mul_transvection_same _ _ r.lt.ne x y).symm

@[simp] theorem elem_neg (r : Root s) (x : R) : r.elem (-x) = (r.elem x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← elem_add, neg_add_cancel, elem_zero]

@[simp] theorem map_elem (f : R →+* S) (r : Root s) (x : R) :
    Unitriangular.map f (r.elem x) = r.elem (f x) :=
  entry_ext fun t => by simp [entry_elem, apply_ite f]

end Root

theorem entry_simple (i : Fin s) (x : R) (r : Root s) :
    entry (simple i x) r = if Root.simple i = r then x else 0 :=
  Root.entry_elem ..

@[simp] theorem simple_zero (i : Fin s) : simple i (0:R) = 1 := Root.elem_zero ..

theorem simple_add (i : Fin s) (x y : R) :
    simple i (x+y) = simple i x * simple i y :=
  Root.elem_add ..

@[simp] theorem simple_neg (i : Fin s) (x : R) : simple i (-x) = (simple i x)⁻¹ :=
  Root.elem_neg ..

@[simp] theorem map_simple (f : R →+* S) (i : Fin s) (x : R) :
    Unitriangular.map f (simple i x) = simple i (f x) :=
  Root.map_elem ..

variable (s) [NeZero s]

@[simp] theorem central_zero : central s (0:R) = 1 := Root.elem_zero ..

@[simp] theorem central_neg (x : R) : central s (-x) = (central s x)⁻¹ := Root.elem_neg ..

@[simp] theorem map_central (f : R →+* S) (x : R) :
    Unitriangular.map f (central s x) = central s (f x) :=
  Root.map_elem ..

end OAI.NumberTheory.ABC.Decoder
end
end
end

section
-- module Solutions.OAIQ845VU.ABC_Homogeneous
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Additional API for weighted homogeneous polynomials. -/

section

namespace OAI.NumberTheory.ABC.Homogeneous

open MvPolynomial

variable {R S M σ τ : Type*} [CommSemiring R] [CommSemiring S] [AddCommMonoid M]
variable {w : σ → M} {v : τ → M} {m : M} {f : MvPolynomial σ R}

lemma smul (hf : IsWeightedHomogeneous w f m) (r : R) :
    IsWeightedHomogeneous w (r • f) m :=
  (weightedHomogeneousSubmodule R w m).smul_mem _ hf

lemma aeval [Algebra R S] (hf : IsWeightedHomogeneous w f m)
    {g : σ → MvPolynomial τ S}
    (hg : ∀ i, IsWeightedHomogeneous v (g i) (w i)) :
    IsWeightedHomogeneous v (aeval g f) m := by
  induction hf using induction_on_C_add_X with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero ..
  | C => rw [aeval_C, MvPolynomial.algebraMap_apply]; exact isWeightedHomogeneous_C ..
  | add _ _ _ _ _ hp hq => rw [map_add]; exact hp.add hq
  | mul_X _ _ i _ hp => rw [map_mul, aeval_X]; exact hp.mul (hg i)

lemma rename (hf : IsWeightedHomogeneous w f m) {g : σ → τ}
    (hg : ∀ i, v (g i) = w i) :
    IsWeightedHomogeneous v (rename g f) m := by
  rw [rename_eq_aeval]
  exact Homogeneous.aeval hf (g := fun i => X (g i)) (fun i =>
    (hg i) ▸ isWeightedHomogeneous_X R v (g i))

lemma reweight {N : Type*} [AddCommMonoid N] (hf : IsWeightedHomogeneous w f m)
    (φ : M →+ N) {w' : σ → N} (hw : ∀ i, w' i = φ (w i)) :
    IsWeightedHomogeneous w' f (φ m) := by
  induction hf using induction_on_C_add_X with
  | zero => exact isWeightedHomogeneous_zero ..
  | C => rw [map_zero]; exact isWeightedHomogeneous_C ..
  | add _ _ _ _ _ hp hq => exact hp.add hq
  | mul_X _ _ i _ hp =>
    rw [map_add, ← hw i]
    exact hp.mul (isWeightedHomogeneous_X ..)

lemma sub {T : Type*} [CommRing T] {p q : MvPolynomial σ T}
    (hp : IsWeightedHomogeneous w p m) (hq : IsWeightedHomogeneous w q m) :
    IsWeightedHomogeneous w (p - q) m :=
  (weightedHomogeneousSubmodule T w m).sub_mem hp hq

end OAI.NumberTheory.ABC.Homogeneous
end
end

section
-- module Solutions.OAIQ845VU.ABC_Witt_Eval
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.NumberTheory.ABC.Witt.W.base_teich _root_.OAI.NumberTheory.ABC.Witt.W.single_zero _root_.OAI.NumberTheory.ABC.Witt.W.slot_single _root_.OAI.NumberTheory.ABC.Witt.WDeg.zero _root_.OAI.NumberTheory.ABC.Witt.WHomog.zero _root_.OAI.NumberTheory.ABC.Witt.WLow.zero _root_.OAI.NumberTheory.ABC.Witt.constantCoeff_invDeriv _root_.OAI.NumberTheory.ABC.Witt.invDeriv_zero _root_.OAI.NumberTheory.ABC.Witt.mem_invSupport_iff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Evaluation and composition on Witt variables

The basic method of proving polynomial identities is mapping to
another coefficient ring, in particular a polynomial ring. For example,
to simplify `g (waeval (...) f)`:
* apply `algHom_waeval` (or `ringHom_waeval`),
* push the resulting `W.map g` through Witt operations with `map_mul`
  etc.,
* simplify on `wx` and on `W.map C`.

We use `[simp]` for elementary formulas such as `map_waeval_wx`,
but not for composition formulas like `algHom_waeval`.
-/

section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {p s : ℕ} {σ τ R A B : Type*}
variable [CommRing R] [CommRing A] [CommRing B]

/-! ## Basic evaluation -/

variable [Fact p.Prime]

/-! ## Mapping Witt vectors -/

/-! ## Composing with evaluation -/

/-! ## Translations -/

theorem waeval_shift_self (x z : σ → W p s R) (f : WP σ s R) :
    waeval x (shift z f) = waeval (z + x) f :=
  waeval_shift x z f

@[simp] theorem constantCoeff_shift (z : σ → W p s R) (f : WP σ s R) :
    constantCoeff (shift z f) = waeval z f := by
  simpa using waeval_shift_self 0 z f

/-! ## Evaluating a Witt ring polynomial -/

end OAI.NumberTheory.ABC.Witt
end
end

section
-- module Solutions.OAIQ845VU.ABC_Witt_WeightsSupport
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary tools for weights and support

* Linearity, bounds and finite boxes for `Finsupp.weight` (we always
  use source `σ →₀ ℕ`).
* Rules for support predicates on multivariate polynomials.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Witt

section

open Finsupp

variable {σ τ M : Type*}

theorem weight_natCast [Semiring M] (w : σ → ℕ) (m : σ →₀ ℕ) :
    weight (fun i => (w i : M)) m = (weight w m : M) := by
  simp [weight_apply, sum, nsmul_eq_mul]

end

open MvPolynomial
variable {σ R S K ι : Type*}

variable [CommSemiring R] [CommSemiring S] [CommRing K]
variable {P Q : (σ →₀ ℕ) → Prop} {f g : MvPolynomial σ R}

theorem OnSupp.sub {f g : MvPolynomial σ K} (hf : OnSupp P f) (hg : OnSupp P g) :
    OnSupp P (f - g) :=
  (restrictSupport K {m | P m}).sub_mem hf hg

end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ845VU.ABC_Witt_WeightsBasic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

theorem Deg.sub {f g : MvPolynomial σ K} (hf : Deg w d f) (hg : Deg w d g) :
    Deg w d (f - g) := OnSupp.sub hf hg

/-! ## Low -/

/-! ## High -/

/-! ## Homog -/

theorem Homog.coeff_eq_zero (hf : Homog w d f) (h : Finsupp.weight w m ≠ d) :
    f.coeff m = 0 :=
  OnSupp.coeff_eq_zero hf h

theorem Homog.constantCoeff_eq_zero (hf : Homog w d f) (h : 0 ≠ d) :
    constantCoeff f = 0 :=
  hf.coeff_eq_zero (m := 0) (by rw [map_zero]; exact h)

/-! ## Comparisons -/

/-! ## Ordinary total degrees -/

end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ845VU.ABC_Witt_Ops
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Witt degree and the ring operations

`WDeg w d x` gives an upper degree bound `d` on a Witt vector `x` of
polynomials with respect to a weight `w`: slot `j` has degree at
most `d p^j`. This bound is preserved under addition; bounds add
under multiplication. Likewise we treat lower bounds `WLow` and
homogeneity `WHomog`, allowing signed weights and bounds.

In particular the ring law homogeneities used in §2 follow here.
Instead of the ghost recursion, we use a Rees algebra argument. Form
Laurent polynomials (even with real exponents) in `t` with coefficients
in our polynomial ring `A`. Take the Rees subring of sums where
the coefficient of `t^e` has degree at most `e`. Now `WDeg w d x` iff
`[t^d] * x` belongs to the Witt ring of this subring: indeed the slots of this
product are `t^(d p^j) x_j` by Teichmüller multiplication. The degree
bounds for addition and multiplication are immediate on this side.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {p s : ℕ} {σ τ R ι : Type*} [CommRing R]
variable {w : τ → ℝ} {d e : ℝ}
variable {x y : W p s (MvPolynomial τ R)}

/-! ## Rees argument -/

/-! ## Degree, lower bound and homogeneity -/

theorem WDeg.mono (hx : WDeg w d x) (h : d ≤ e) : WDeg w e x :=
  fun j => (hx j).mono (mul_le_mul_of_nonneg_right h (pow_nonneg (Nat.cast_nonneg _) _))

variable [Fact p.Prime]

theorem WHomog.mul (hx : WHomog w d x) (hy : WHomog w e y) : WHomog w (d+e) (x * y) :=
  .of (hx.deg.mul hy.deg) (hx.low.mul hy.low)

/-! ## More operation bounds -/

variable {t : Finset ι} {z : ι → W p s (MvPolynomial τ R)}

theorem WDeg.map_C {x : W p s R} : WDeg w 0 (W.map C x) := by
  intro j; rw [zero_mul, W.slot_map]; exact Deg.C le_rfl

theorem WHomog.sum (h : ∀ i ∈ t, WHomog w d (z i)) : WHomog w d (∑ i ∈ t, z i) :=
  Finset.sum_induction _ _ (fun _ _ => WHomog.add) WHomog.zero h

theorem WHomog.map_C {x : W p s R} : WHomog w 0 (W.map C x) := by
  intro j; rw [zero_mul, W.slot_map]; exact Homog.C rfl

end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ845VU.ABC_Witt_Bounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Substitution bounds

Here we combine the `WDeg`, `WLow`, `WHomog` and `WEnergy` calculus
with substitution via `waeval`. In particular `Deg.shift` for
translation by a fixed tuple.

See also `ABC.Witt.Expand` for substitution by Witt ring polynomials.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {p s : ℕ} {σ τ R S : Type*} [CommRing R] [CommRing S]
variable {v : σ → ℝ} {w : τ → ℝ} {d : ℝ}

/-! ## The weights -/

/-! ## Variable and substitution rules -/

section
variable [Algebra R S]
variable {i : σ} {f : WP σ s R} {v' : σ × Fin s → ℝ}
variable {x : σ → W p s (MvPolynomial τ S)}

protected theorem WDeg.wx :
    WDeg (wt p) 1 (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => by rw [one_mul]; exact Deg.X le_rfl

theorem Deg.waeval_wt (hf : Deg (wt p) d f)
    (hx : ∀ i, WDeg w 1 (x i)) :
    Deg w d (Witt.waeval x f) :=
  hf.waeval fun i j => by simpa only [wt, one_mul] using hx i j

protected theorem WHomog.wx :
    WHomog (wt p) 1 (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => by rw [one_mul]; exact Homog.X rfl

theorem Homog.waeval_wt (hf : Homog (wt p) d f)
    (hx : ∀ i, WHomog w 1 (x i)) :
    Homog w d (Witt.waeval x f) :=
  hf.waeval fun i j => by simpa only [wt, one_mul] using hx i j

end

/-! ## Translations -/

variable [Fact p.Prime] {f : WP σ s R}

protected theorem Deg.shift (hf : Deg (wt p) d f) (z : σ → W p s R) :
    Deg (wt p) d (Witt.shift z f) :=
  hf.waeval_wt fun _ => (WDeg.map_C.mono zero_le_one).add WDeg.wx

end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Shared_MvPolynomial_Coefficient
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coefficient extraction in multi-index order -/

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]

-- `MvPolynomial.coeff` (exponent before the polynomial) is now in Mathlib.

theorem coeff_C_apply [DecidableEq σ] (m : σ →₀ ℕ) (a : R) :
  coeff m (C a : MvPolynomial σ R) = if 0 = m then a else 0 :=
  coeff_C m a

end MvPolynomial
end

section
-- module Solutions.OAIQ845VU.ABC_Witt_Translate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.NumberTheory.ABC.Witt.W.base_teich _root_.OAI.NumberTheory.ABC.Witt.W.single_zero _root_.OAI.NumberTheory.ABC.Witt.W.slot_single _root_.OAI.NumberTheory.ABC.Witt.WDeg.zero _root_.OAI.NumberTheory.ABC.Witt.WHomog.zero _root_.OAI.NumberTheory.ABC.Witt.WLow.zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Invariant Taylor expansion

Witt translation by a formal increment gives rise to invariant derivatives,
indexed by monomials. We give polynomial identities expressing this action:
evaluation (`waeval_invDeriv`, `waeval_add`), product rule, commutativity.
These complement §2 "Substitution and translation" of the manuscript.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {σ R A : Type*} [CommRing R] [CommRing A]
variable {p s : ℕ} [Fact p.Prime]

section
variable (p)

theorem invDeriv_C [DecidableEq σ] (m : σ × Fin s →₀ ℕ) (r : R) :
    invDeriv p m (C r) = if 0 = m then C r else 0 := by
  simp [invDeriv_apply, coadd, coeff_C]

end

end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ845VU.ABC_Polar_DualPull
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Linear maps on Witt variables

This file gives the change-of-variables formula for Taylor coefficients
under pullback by an integral matrix.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Polar

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {I J : Type*} [Fintype J] {K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime]

variable (A : I → J → ℤ)

lemma encode_apply (x : J → K) (i : I) : encode A x i = ∑ j, (A i j : K) * x j := rfl

lemma map_encode {L : Type*} [CommRing L] (g : K →+* L) (x : J → K) (i : I) :
    g (encode A x i) = encode A (fun j => g (x j)) i := by simp [encode_apply]

lemma waeval_pull {L : Type*} [CommRing L] [Algebra K L]
    (x : J → W p s L) (f : WP I s K) :
    waeval x (pull p A f) = waeval (encode A x) f := by
  rw [pull, algHom_waeval]
  exact waeval_congr (fun _ => by simp [map_encode]) f

variable (p)

lemma constantCoeff_pull (f : WP I s K) : constantCoeff (pull p A f) = constantCoeff f := by
  simpa using waeval_pull A (0 : J → W p s K) f

/-- Compute each Taylor coefficient after pullback. The sum itself is also
pulled back. This makes covariance of invariant operators easy to read off. -/
lemma invDeriv_pull (m : J × Fin s →₀ ℕ) (f : WP I s K) :
    invDeriv p m (pull p A f) =
      pull p A (∑ n ∈ invSupport p f, monomial n ((pull p A (invDeriv p n f)).coeff m)) := by
  let x : J → W p s (WP J s (WP J s K)) := wx
  let y : J → W p s (WP J s (WP J s K)) := fun i => W.map C (wx i)
  have ex (g : WP J s K) : waeval x g = map C g := by
    rw [waeval, ← aeval_map_algebraMap (WP J s K)]
    exact waeval_wx (p := p) _
  have ey (g : WP J s K) : waeval y g = C g :=
    (algHom_eq_waeval p (IsScalarTower.toAlgHom K _ _) g).symm
  have e0 : invDeriv p m (pull p A f) = (waeval (y + x) (pull p A f)).coeff m := by
    rw [← waeval_wx (p := p) (invDeriv p m _), waeval_invDeriv]
    rfl
  rw [e0, add_comm y x, waeval_pull, map_add, waeval_add, coeff_sum_apply, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← waeval_pull, ← waeval_pull, ex, ey, mul_comm, coeff_C_mul_apply, coeff_map_apply]
  rw [mul_comm, C_mul', ← map_smul, smul_monomial, smul_eq_mul, mul_one]

lemma homog_encode (i : I) :
    WHomog (wt p) 1 (encode A (wx (p := p) (s := s) (R := K)) i) := by
  rw [encode_apply]
  refine WHomog.sum fun j _ => ?_
  simpa using WHomog.mul
    (WHomog.map_C (x := (A i j : W p s K))) (WHomog.wx (i := j))

variable {p}

lemma pull_homog {d : ℝ} {f : WP I s K}
    (hf : Homog (wt p) d f) : Homog (wt p) d (pull p A f) :=
  hf.waeval_wt (homog_encode p A)

lemma pull_deg {d : ℝ} {f : WP I s K}
    (hf : Deg (wt p) d f) : Deg (wt p) d (pull p A f) :=
  hf.waeval_wt (fun i => (homog_encode p A i).deg)

end OAI.NumberTheory.ABC.Polar
end
end
end

section
-- module Solutions.OAIQ845VU.ABC_Polar_DualPairing
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Duality on a truncated range

A couple of elementary conveniences for working in an ambient polynomial ring
when our duality is perfect only on a fixed restricted-support subspace.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Polar

open MvPolynomial

variable {K V σ : Type*} [Field K] [AddCommGroup V] [Module K V]

namespace PerfectOn

variable {b : V →ₗ[K] V →ₗ[K] K} {S : Submodule K V}

lemma ext_right (h : PerfectOn b S) {x x' : V} (hx : x ∈ S) (hx' : x' ∈ S)
    (e : ∀ y ∈ S, b y x = b y x') : x = x' := by
  let f := b.compl₁₂ S.subtype S.subtype
  let : f.IsPerfPair := h
  have he : (⟨x, hx⟩ : S) = ⟨x', hx'⟩ :=
    (LinearMap.IsPerfPair.bijective_right f).injective (LinearMap.ext fun y => e y y.property)
  exact congrArg Subtype.val he

lemma mem_response (h : PerfectOn b S) (l : Module.Dual K V) :
    h.response l ∈ S := (show ∀ x : S, (x : V) ∈ S from Subtype.property) _

lemma apply_response (h : PerfectOn b S) (l : Module.Dual K V) {y : V} (hy : y ∈ S) :
    b y (h.response l) = l y :=
  let f := b.compl₁₂ S.subtype S.subtype
  letI : f.IsPerfPair := h
  f.apply_toPerfPair_flip (S.dualRestrict l) ⟨y, hy⟩

end PerfectOn

lemma detect_monomial (f : MvPolynomial σ K →ₗ[K] V) {x : MvPolynomial σ K} (h : f x ≠ 0) :
    ∃ m ∈ x.support, f (monomial m 1) ≠ 0 := by
  contrapose! h
  rw [x.as_sum, map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  simpa only [← map_smul, smul_zero, smul_monomial, smul_eq_mul, mul_one] using
    congrArg ((x.coeff m) • ·) (h m hm)

variable {b : MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K}
variable {M : Type*} [AddCommMonoid M]

namespace GradedPair

variable {w : σ → M}

lemma flip (h : GradedPair b w) : GradedPair b.flip w := fun _ _ h' => (h h').symm

lemma detect_overlap (h : GradedPair b w) {x y : MvPolynomial σ K} (hxy : b x y ≠ 0) :
    ∃ m ∈ x.support, ∃ n ∈ y.support, Finsupp.weight w m = Finsupp.weight w n := by
  obtain ⟨m, hm, h'⟩ := detect_monomial (b.flip y) hxy
  obtain ⟨n, hn, h''⟩ := detect_monomial (b (monomial m 1)) h'
  exact ⟨m, hm, n, hn, h h''⟩

/-- If `m` occurs, some monomial in the truncated range of the same
grade detects a nonzero pairing. -/
lemma detect_support (h : GradedPair b w) {S : Set (σ →₀ ℕ)}
    (hp : PerfectOn b (restrictSupport K S))
    {x : MvPolynomial σ K} (hx : x ∈ restrictSupport K S) {m : σ →₀ ℕ}
    (hm : m ∈ x.support) :
    ∃ n ∈ S, Finsupp.weight w n = Finsupp.weight w m ∧ b (monomial n 1) x ≠ 0 := by
  classical
  let x' := weightedHomogeneousComponent w (Finsupp.weight w m) x
  have hx' : x' ∈ restrictSupport K S := by
    rw [mem_restrictSupport_iff, support_weightedHomogeneousComponent]
    exact Set.Subset.trans (Finset.coe_subset.mpr (Finset.filter_subset ..)) hx
  have hex : ∃ y ∈ restrictSupport K S, b y x' ≠ 0 := by
    by_contra! hc
    have e : x' = 0 := hp.ext_right hx' (Submodule.zero_mem _) fun y hy =>
      (hc y hy).trans (map_zero _).symm
    exact mem_support_iff.mp hm (by
      simpa [x', coeff_weightedHomogeneousComponent] using
        congrArg (fun q => MvPolynomial.coeff m q) e)
  obtain ⟨y, hy, h'⟩ := hex
  obtain ⟨n, hn, hn'⟩ := detect_monomial (b.flip x') h'
  change b (monomial n 1) x' ≠ 0 at hn'
  obtain ⟨a, ha, hna⟩ := detect_monomial _ hn'
  rw [support_weightedHomogeneousComponent] at ha
  have e := (h hna).trans (Finset.mem_filter.mp ha).2
  refine ⟨n, hy hn, e, fun hc => ?_⟩
  obtain ⟨a', ha', hna'⟩ := detect_monomial (b (monomial n 1)) (x := x' - x)
    (by rw [map_sub, hc, sub_zero]; exact hn')
  exact mem_support_iff.mp ha' (by simp [x', coeff_weightedHomogeneousComponent, ← h hna', e])

end GradedPair

end OAI.NumberTheory.ABC.Polar
end
end
end

section
-- module Solutions.OAIQ845VU.ABC_Polar_DualAction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local instance] OAI.starSubalgebraCommCStarAlgebra

/-!
# Lowering operators

An action here means a commuting family of operators on a polynomial space
indexed by the same variables, packaged via substitution. We pair a polynomial
in the operators with a polynomial in the variables by applying the operator
and taking constant term. We prove a short criterion for perfectness on a
truncated range when there are finitely many variables with weights at
least one. If each operator lowers degree by the weight of the corresponding
variable, and only constants are killed by all the operators (in that range),
we have a perfect pairing in the range.

Here the polynomial on the operator side is formal/symbolic too — perfectness
both implies it has no relations (in the range) and identifies it with all the
distributions (in the range), in the application to Witt vectors.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Polar

open OAI.NumberTheory.ABC.Witt MvPolynomial

namespace Action

variable {σ K : Type*} [Field K]

variable (a : Action σ K)

namespace Lowers
variable {a} {w : σ → ℝ}

lemma graded (ha : a.Lowers w) : GradedPair a.pair w := by
  intro m n h
  apply (sub_eq_zero.mp ?_).symm
  by_contra hn
  exact h (by
    rw [pair_apply]
    exact (ha.homog (Homog.monomial rfl) (Homog.monomial rfl)).constantCoeff_eq_zero (Ne.symm hn))

end Lowers
end Action

variable {σ K : Type*} [Field K]

/-! ## Intertwining -/

/-! ## Further graded pairing lemmas -/

/-- If the functional vanishes above the range, the pairing equation solved by
`PerfectOn.response` holds on the entire space. -/
lemma GradedPair.apply_response_all {w : σ → ℝ} {d : ℝ}
    {b : MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K}
    (h : GradedPair b w)
    (hp : PerfectOn b (through K w d)) (l : Module.Dual K (MvPolynomial σ K))
    (hvanish : ∀ m, d < Finsupp.weight w m → l (monomial m 1) = 0)
    (y : MvPolynomial σ K) : b y (hp.response l) = l y := by
  by_contra hc
  obtain ⟨m, _, hm⟩ := detect_monomial (b.flip (hp.response l) - l) (x := y) (sub_ne_zero.mpr hc)
  have hm' : b (monomial m 1) (hp.response l) ≠ l (monomial m 1) := sub_ne_zero.mp hm
  rcases le_or_gt (Finsupp.weight w m) d with e | e
  · exact hm' (hp.apply_response _ (Deg.monomial e))
  rw [hvanish m e] at hm'
  obtain ⟨n, hn, h'⟩ := detect_monomial _ hm'
  rw [h h'] at e
  exact e.not_ge (hp.mem_response l hn)

lemma PerfectOn.ext_monomial {b : MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K}
    {w : σ → ℝ} {d : ℝ} (hp : PerfectOn b (through K w d))
    {g f : MvPolynomial σ K} (hg : Deg w d g) (hf : Deg w d f)
    (h : ∀ m, Finsupp.weight w m ≤ d → b (monomial m 1) g = b (monomial m 1) f) :
    g = f := by
  refine hp.ext_right hg hf fun y hy => ?_
  by_contra hc
  obtain ⟨m, hm, e⟩ := detect_monomial (b.flip g - b.flip f) (x := y) (sub_ne_zero.mpr hc)
  exact sub_ne_zero.mp e (h m (hy hm))

lemma GradedPair.zero_of_deg_lt {b : MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K}
    {w : σ → ℝ} {d e : ℝ} (hb : GradedPair b w)
    {u f : MvPolynomial σ K} (hu : Homog w e u) (hf : Deg w d f) (h : d < e) : b u f = 0 := by
  by_contra hc
  obtain ⟨m, hm, n, hn, e'⟩ := hb.detect_overlap hc
  exact h.not_ge (((hu m hm).symm.trans e').le.trans (hf n hn))

lemma Action.Lowers.deg' {a : Action σ K} {w : σ → ℝ} (ha : a.Lowers w) (hw : ∀ i, 0 ≤ w i)
    (u) {d : ℝ} {g} (hg : Deg w d g) : Deg w d (a u g) := by
  simpa using ha.deg (u := u) (Low.any hw) hg

end OAI.NumberTheory.ABC.Polar
end
end
end

section
-- module Solutions.OAIQ845VU.ABC_Polar_DualWittAction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A polynomial presentation of Witt distributions in low weights

Work over a field of characteristic `p`, on finitely many Witt variables of
length `s ≥ 1`. We build an action on scalar polynomials in these variables
by the operators for extracting slot-zero increments of exponent `p ^ h` for
`h < s`. If they all kill a polynomial of degree below `p ^ s`,
lower-weight induction and commutation show that each of its (positive)
Taylor coefficients is constant as a function of the base point. Thus it is,
up to a constant, additive. A formally additive polynomial on Witt vectors can
involve only the base slots: such a function kills pW, which is exactly
the kernel of the base over perfect fields. Additive polynomial classification
then shows that our extractions would have detected any nonconstant term.

Consequently our action exhibits a perfect pairing on each truncated range of
weights below `p ^ s`. This uses that we're on genuine Witt vectors, before the
first specialization of §5.3. For the specialized group law, the description
of the additive polynomials and thus of dual generators can be different.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Polar
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {I : Type} {p s : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]

lemma tests_ne_zero (i : I × Fin s) : tests p i ≠ 0 := by
  simp [tests, (Fact.out (p := p.Prime)).ne_zero]

/-! ## Additive polynomials -/

/-! ## The lowering action -/

lemma shift_wlower (z : I → W p s K) (u f : WP I s K) :
    shift z (wlower p u f) = wlower p u (shift z f) := by
  apply Action.commutes_with _ (shift z).toLinearMap _ u f
  intro i g; rw [wlower_X]; exact shift_invDeriv ..

variable (p) in
lemma coeff_wlower (m : I × Fin s →₀ ℕ) (u f : WP I s K) :
    (wlower p u f).coeff m = (wlower p).pair u (invDeriv p m f) := by
  rw [← constantCoeff_invDeriv p, invDeriv_wlower, Action.pair_apply]

variable (p)

omit [Fact p.Prime] in
lemma wt_tests (i : I × Fin s) : Finsupp.weight (wt p) (tests p i) = wt p i := by
  simp [tests, wt, Finsupp.weight_single]

/-! ## Perfectness in low weights -/

end OAI.NumberTheory.ABC.Polar
end
end
end

section
-- module Solutions.OAIQ845VU.ABC_Polar_DualPush
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.ABC.Witt.Jet.refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pushing distributions along the encoding

The transpose of pullback acts on test distributions. We compute it
on the low-weight generators and prove the linear-part formula; see
`image_coeff`, `pair_pull`. Its linear part can be tested directly
on the corresponding primitive elements of the coalgebra (= additive
polynomials).
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Polar

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {I J : Type} {p s : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]

variable (p)

/-! ## Linear coefficient extraction by primitives -/

lemma tests_injective : Function.Injective (tests (I := I) (s := s) p) := by
  intro i j h
  have hw : wt p i = wt p j := by rw [← wt_tests, ← wt_tests, h]
  have e : i.2.val = j.2.val := (pow_right_strictMono₀ (show 1 < (p : ℝ) from by
    exact_mod_cast (Fact.out (p := p.Prime)).one_lt)).injective hw
  refine Prod.ext (by_contradiction fun he => ?_) (Fin.ext e)
  have := DFunLike.congr_fun h (i.1, 0)
  simp [tests, ne_comm.mp he, (Fact.out (p := p.Prime)).ne_zero] at this

lemma coeff_tests_additive (i j : I × Fin s) [Decidable (i = j)] :
    (additive (K := K) p i).coeff (tests p j) = if i = j then 1 else 0 := by
  classical
  rw [additive, coeff_X_pow]
  exact if_congr ((tests_injective p).eq_iff) rfl rfl

lemma pair_unit (u : WP I s K) : (wlower p).pair u 1 = constantCoeff u := by
  classical
  induction u using MvPolynomial.induction_on with
  | C r => rw [Action.pair_apply, Action.C_apply, ← C_mul', mul_one]
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | mul_X u i _ =>
    have : wlower p (X i) (1 : WP I s K) = 0 := by
      rw [wlower_X, ← C_1, invDeriv_C, ite_eq_right (Ne.symm (tests_ne_zero i))]
    rw [Action.pair_mul, this]
    simp

variable [CharP K p]

lemma wlower_X_additive (i j : I × Fin s) [Decidable (i = j)] :
    wlower p (X j) (additive (K := K) p i) = if i = j then 1 else 0 := by
  classical
  rw [wlower_X, ← waeval_wx (p := p) (invDeriv p _ _), waeval_invDeriv, additive]
  rw [map_pow, waeval_X, ← W.base_apply, map_add, W.base_map, base_wx, base_wx,
      add_pow_char_pow, ← C_pow, coeff_add_apply, coeff_C_apply,
      ite_eq_right (Ne.symm (tests_ne_zero j)), zero_add,
      coeff_X_pow]
  exact if_congr ((tests_injective p).eq_iff) rfl rfl

lemma pair_additive (u : WP I s K) (i : I × Fin s) :
    (wlower p).pair u (additive p i) = u.coeff (Finsupp.single i 1) := by
  classical
  induction u using MvPolynomial.induction_on with
  | C r =>
    rw [Action.pair_apply, Action.C_apply, ← C_mul']
    simp [additive, (Fact.out (p := p.Prime)).ne_zero]
    simp [eq_comm]
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, coeff_add_apply, h₁, h₂]
  | mul_X u j _ =>
    rw [Action.pair_mul, wlower_X_additive, coeff_mul_X']
    by_cases h : i = j
    · subst j; simp [pair_unit, ← constantCoeff_eq]
    · simp [h, Ne.symm h]

variable [Fintype I] [Fintype J]

omit [Fintype I] in
lemma pull_additive (A : I → J → ℤ) (i : I × Fin s) :
    pull p A (additive (K := K) p i) =
      ∑ j, C (A i.1 j : K) * additive p (j, i.2) := by
  rw [additive, pull, map_pow, waeval_X, ← W.base_apply, map_encode, encode_apply, sum_pow_char_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow, base_wx, map_intCast, ← iterateFrobenius_def, map_intCast]
  rfl

/-! ## Pushforward as polynomial substitution -/

variable (A : I → J → ℤ)

lemma pair_image (j : J × Fin s) (f : WP I s K) :
    (wlower p).pair (image p A j) f = (pull p A f).coeff (tests p j) := by
  refine (wlower_lowers p).graded.flip.apply_response_all _ _ (fun m hm => ?_) f
  change (pull p A _).coeff _ = 0
  exact (pull_homog A (Homog.monomial rfl)).coeff_eq_zero (by rw [wt_tests]; exact hm.ne)

lemma image_homog (j : J × Fin s) :
    Homog (wt p) (wt p j) (image (K := K) p A j) := by
  have h : wt p j < (p : ℝ) ^ s := pow_lt_pow_right₀ (by
    exact_mod_cast (Fact.out (p := p.Prime)).one_lt) j.2.isLt
  intro m hm
  obtain ⟨n, -, e, hn⟩ :=
    (wlower_lowers p).graded.flip.detect_support (wlower_perfect p h).flip
      ((wlower_perfect p h).flip.mem_response _) hm
  change (wlower p).pair (image (K := K) p A j) (monomial n 1) ≠ 0 at hn
  rw [pair_image] at hn
  rw [← e, ← wt_tests]
  exact (pull_homog A (Homog.monomial rfl) _ (mem_support_iff.mpr hn)).symm

/-- The linear part is given by the encoding matrix. -/
lemma image_coeff (i : I) (j : J) (h : Fin s) :
    (image p A (j, h)).coeff (Finsupp.single (i, h) 1) = (A i j : K) := by
  classical
  rw [← pair_additive p, pair_image, pull_additive, coeff_sum_apply]
  simp only [coeff_C_mul_apply, coeff_tests_additive]
  simp

/-- Chain rule for a generator. -/
lemma chain_image (j : J × Fin s) (f : WP I s K) :
    pull p A (wlower p (image p A j) f) = wlower p (X j) (pull p A f) := by
  classical
  rw [wlower_X, invDeriv_pull]
  apply congrArg
  ext m
  change coeff m _ = coeff m _
  rw [coeff_wlower, pair_image, coeff_sum_apply]
  simp only [coeff_monomial_apply, Finset.sum_ite_eq', mem_invSupport_iff]
  split <;> rename_i hm
  · rfl
  simp [not_not.mp hm]

lemma chain_poly (u : WP J s K) (f : WP I s K) :
    pull p A (wlower p (aeval (image p A) u) f) = wlower p u (pull p A f) := by
  refine intertwine ((wlower p).comp (aeval (image p A))) (wlower p)
    (pull p A).toLinearMap ?_ u f
  intro i g
  rw [AlgHom.comp_apply, aeval_X]
  exact chain_image ..

/-- Substitution by `image` indeed implements pushforward. -/
lemma pair_pull (u : WP J s K) (f : WP I s K) :
    (wlower p).pair u (pull p A f) = (wlower p).pair (aeval (image p A) u) f := by
  rw [Action.pair_apply, ← chain_poly, constantCoeff_pull, Action.pair_apply]

end OAI.NumberTheory.ABC.Polar
end
end
end

section
-- module Solutions.OAIQ845VU.ABC_Polar_RetractionAPI
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Using a triangular retraction

`Retraction.aeval_mul` gives the module identity for any homogeneous input,
and `TriRetraction.kill_channel` turns the individual variable caps into
vanishing above the channel degree bound sqP.
-/

section
open MvPolynomial

namespace OAI.NumberTheory.ABC.Polar
variable {I J : Type*}

namespace Retraction
variable {K : Type*} [CommSemiring K]
  {wI : I → ℕ} {wJ : J → ℕ} {E : J → MvPolynomial I K}
  {D : ℕ} {cap : I → ℕ} (r : Retraction wI wJ E D cap)

/-- Extend `intertwines` to arbitrary homogeneous `f`. -/
lemma aeval_mul (hE : ∀ j, IsWeightedHomogeneous wI (E j) (wJ j))
    {f : MvPolynomial J K} {g : MvPolynomial I K} {m n : ℕ}
    (hf : IsWeightedHomogeneous wJ f m) (hg : IsWeightedHomogeneous wI g n)
    (hD : m + n ≤ D) :
    r.L (aeval E f * g) = f * r.L g := by
  induction hf using Homogeneous.induction_on_C_add_X with
  | zero => simp
  | C => rw [aeval_C, algebraMap_eq, C_mul', C_mul', map_smul]
  | add _ _ _ _ _ hp hq => rw [map_add, add_mul, add_mul, map_add, hp hD, hq hD]
  | mul_X _ _ i hp ih =>
    rw [mul_comm _ (X i), map_mul (aeval E), aeval_X, mul_assoc,
      r.intertwines i ((Homogeneous.aeval hp hE).mul hg) (by omega), ih (by omega), mul_assoc]

/-- The caps imply vanishing on monomials outside the box. -/
lemma kill_support {g : MvPolynomial I K}
    (hg : ∀ d ∈ g.support, ∃ i, cap i ≤ d i) :
    r.L g = 0 := by
  rw [g.as_sum, map_sum]
  apply Finset.sum_eq_zero
  intro d hd
  obtain ⟨i, hi⟩ := hg d hd
  rw [← tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi), monomial_add_single,
    mul_comm, r.kill]

end Retraction

/-- If one channel is over weight sqP, at least one of the caps is reached. -/
lemma TriRetraction.kill_channel {p s D q : ℕ}
    {E : J × Fin s → MvPolynomial (I × Fin s) (ZMod p)}
    (r : TriRetraction E D q) (i : I)
    {g : MvPolynomial (I × Fin s) (ZMod p)}
    (hg : ∀ d ∈ g.support, s * q * p ^ (s - 1) < ∑ h : Fin s, d (i, h) * p ^ h.val) :
    r.L g = 0 := by
  apply r.kill_support
  intro d hd
  by_contra! h
  apply (hg d hd).not_ge
  calc
    _ ≤ ∑ _ : Fin s, q * p ^ (s - 1) := Finset.sum_le_sum fun a _ => by
        calc
          _ ≤ genCap p q (i, a) * p ^ a.val := Nat.mul_le_mul_right _ (h _).le
          _ = q * p ^ (s - 1) := by
            unfold genCap
            rw [mul_assoc, ← pow_add]
            exact congrArg (fun k => q * p ^ k) (Nat.sub_add_cancel (by omega))
    _ = _ := by simp [mul_assoc]

end OAI.NumberTheory.ABC.Polar
end
end

section
-- module Solutions.OAIQ845VU.ABC_Polar_DualTransfer
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.ABC.Witt.Jet.refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transposing the retraction

We obtain the desired extension of Witt polynomials by transposing a module
retraction (cf. §5.2). Here our module retraction is supplied directly on
the polynomial presentation in the truncated range.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Polar

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {p s : ℕ} {I J : Type}

/-! ## Crossing from real weights (Witt degree) to natural weights (retraction system) -/

lemma weight_wt (m : I × Fin s →₀ ℕ) :
    Finsupp.weight (wt p) m = (Finsupp.weight (genWeight p) m : ℝ) := by
  have : wt (σ := I) (s := s) p = fun i => (genWeight p i : ℝ) := by
    ext; simp [wt, genWeight]
  rw [this, Witt.weight_natCast]

lemma homog_wt_iff {K : Type*} [Field K] {g : WP I s K} {n : ℕ} :
    Homog (wt p) n g ↔ IsWeightedHomogeneous (genWeight p) g n := by
  simp [Homog, OnSupp, weight_wt, mem_support_iff, IsWeightedHomogeneous]

variable [Fintype I] [Fintype J] [Fact p.Prime] [NeZero s]

lemma image_isWeightedHomogeneous (A : I → J → ℤ) (j : J × Fin s) :
    IsWeightedHomogeneous (genWeight p) (image (K := ZMod p) p A j) (genWeight p j) := by
  apply homog_wt_iff.mp; simpa [genWeight, wt] using image_homog p A j

/-! ## Construction and degree bounds -/

variable {A : I → J → ℤ} {D q : ℕ}
    (r : TriRetraction (s := s) (image (K := ZMod p) (s := s) p A) D q)
    (hD : (D : ℝ) < (p : ℝ) ^ s)

lemma transfer_deg (g : WP J s (ZMod p)) : Deg (wt p) D (transfer r hD g) :=
  (wlower_perfect p hD).mem_response _

lemma pair_transfer (g : WP J s (ZMod p)) {u : WP I s (ZMod p)} (hu : Deg (wt p) D u) :
    (wlower p).pair u (transfer r hD g) = (wlower p).pair (r.L u) g :=
  (wlower_perfect p hD).apply_response _ hu

lemma ret_monomial_homog (m : I × Fin s →₀ ℕ) :
    Homog (wt p) (Finsupp.weight (wt p) m) (r.L (monomial m 1)) := by
  rw [weight_wt, homog_wt_iff]
  exact r.homog (isWeightedHomogeneous_monomial _ _ _ rfl)

/-- Gradedness of the transfer. -/
lemma support_transfer (g : WP J s (ZMod p)) {m}
    (hm : m ∈ (transfer r hD g).support) :
    ∃ n ∈ g.support, Finsupp.weight (wt p) n = Finsupp.weight (wt p) m := by
  obtain ⟨m', hm', e, hn⟩ :=
    (wlower_lowers p).graded.detect_support (wlower_perfect p hD) (transfer_deg r hD g) hm
  rw [pair_transfer _ _ _ (Deg.monomial hm')] at hn
  obtain ⟨k, hk, n, hn', e'⟩ := (wlower_lowers p).graded.detect_overlap hn
  exact ⟨n, hn', by rw [← e', ret_monomial_homog r m' _ hk, e]⟩

lemma transfer_one : transfer r hD 1 = 1 := by
  classical
  ext m
  by_cases hm : m = 0
  · subst m
    rw [← constantCoeff_eq, ← (wlower p).pair_one,
      pair_transfer r hD _ (Deg.one (Nat.cast_nonneg D)), r.one, Action.pair_one]
    simp
  rw [coeff_one, ite_eq_right (Ne.symm hm)]
  by_contra h
  obtain ⟨n, hn, e⟩ := support_transfer r hD 1 (mem_support_iff.mpr h)
  simp only [support_one, Finset.mem_singleton] at hn
  exact (slot_weight_ge_one p hm).not_gt (by rw [← e, hn, map_zero]; exact zero_lt_one)

/-- Channel degree bound. -/
lemma transfer_axis [DecidableEq I] (g : WP J s (ZMod p)) (i : I) :
    Deg (fun x => if x.1 = i then wt p x else 0)
      ((s : ℝ) * q * (p : ℝ) ^ (s - 1)) (transfer r hD g) := by
  intro m hm
  let v (j : I) : ℝ := if j = i then 1 else 0
  obtain ⟨m', hm', e, hn⟩ :=
    (wlower_scaled p v).graded.detect_support (wlower_perfect p hD) (transfer_deg r hD g) hm
  have ec : Finsupp.weight (scaledWt p v) m' =
      (↑(∑ h : Fin s, m' (i, h) * p ^ h.val) : ℝ) := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype]
    · rw [Fintype.sum_prod_type]
      simp [scaledWt, v, wt]
    · simp
  rw [pair_transfer _ _ _ (Deg.monomial hm')] at hn
  rw [show (fun x : I × Fin s => if x.1 = i then wt p x else 0) =
    scaledWt p v from funext fun x => by simp [scaledWt, v], ← e, ec]
  suffices (∑ h : Fin s, m' (i, h) * p ^ h.val) ≤ s * q * p ^ (s - 1) by exact_mod_cast this
  by_contra! h
  exact hn (by
    rw [r.kill_channel i]
    · simp
    · simpa using h)

/-! ## Equivariance -/

/-- The dual of the module property. We apply the action on the transferred
polynomial before pulling back, so we are probing even transverse directions. -/
lemma pull_wlower_transfer {g : WP J s (ZMod p)} (hg : Deg (wt p) D g)
    {m : ℕ} {u : WP I s (ZMod p)} (hu : IsWeightedHomogeneous (genWeight p) u m) :
    pull p A (wlower p u (transfer r hD g)) = wlower p (r.L u) g := by
  refine (wlower_perfect p hD).ext_monomial
    (pull_deg A ((wlower_lowers p).deg' (wt_nonneg p) _ (transfer_deg r hD g)))
    ((wlower_lowers p).deg' (wt_nonneg p) _ hg) ?_
  intro d _
  rw [pair_pull, ← Action.pair_mul, ← Action.pair_mul]
  let n := Finsupp.weight (genWeight p) d
  have hv : IsWeightedHomogeneous (genWeight p) (monomial d (1 : ZMod p)) n :=
    isWeightedHomogeneous_monomial _ _ _ rfl
  have h₁ := homog_wt_iff.mpr ((Homogeneous.aeval hv (image_isWeightedHomogeneous A)).mul hu)
  rcases le_or_gt (n + m) D with h | h
  · rw [pair_transfer r hD _ (h₁.deg.mono (by exact_mod_cast h)),
        r.aeval_mul (image_isWeightedHomogeneous A) hv hu h]
  · have h₂ := homog_wt_iff.mpr (hv.mul (r.homog hu))
    rw [(wlower_lowers p).graded.zero_of_deg_lt h₁ (transfer_deg r hD g) (by exact_mod_cast h),
        (wlower_lowers p).graded.zero_of_deg_lt h₂ hg (by exact_mod_cast h)]

/-- Evaluate `pull_wlower_transfer` at a translating point. -/
lemma shift_transfer {g : WP J s (ZMod p)} (hg : Deg (wt p) D g)
    (z : J → W p s (ZMod p)) :
    shift (encode A z) (transfer r hD g) = transfer r hD (shift z g) := by
  refine (wlower_perfect p hD).ext_monomial (Deg.shift (transfer_deg r hD g) _)
    (transfer_deg r hD _) ?_
  intro m hm
  rw [pair_transfer r hD _ (Deg.monomial hm), Action.pair_apply, Action.pair_apply,
    ← shift_wlower, ← shift_wlower, constantCoeff_shift, constantCoeff_shift,
    ← waeval_pull, pull_wlower_transfer r hD hg (isWeightedHomogeneous_monomial _ _ _ rfl)]

lemma jet_transfer {f g : WP J s (ZMod p)} (hf : Deg (wt p) D f) (hg : Deg (wt p) D g)
    {z : J → W p s (ZMod p)} {b : ℝ}
    (h : Jet z b f g) :
    Jet (encode A z) b (transfer r hD f) (transfer r hD g) := by
  rw [Jet, ← map_sub, shift_transfer r hD (hf.sub hg)]
  intro m hm
  obtain ⟨n, hn, e⟩ := support_transfer r hD _ hm
  exact (h _ hn).trans_eq e

end OAI.NumberTheory.ABC.Polar
end
end
end

section
-- module Solutions.OAIQ845VU.ABC_Polar_LinearFold
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Folding from the square-free case

To achieve cap q, replace each variable by the sum of q−1 copies
and apply a retraction for the repeated matrix with cap two. Modulo
the squares of the copies, the sum itself has q-th power zero.
-/

namespace OAI.NumberTheory.ABC.Polar

private lemma sum_pow_mem {T R : Type*} [CommSemiring R] (I : Ideal R)
    (x : T → R) (hx : ∀ t, x t ^ 2 ∈ I) (s : Finset T) :
    (∑ t ∈ s, x t) ^ (s.card + 1) ∈ I := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert t s ht ih =>
    rw [Finset.sum_insert ht, Finset.card_insert_of_notMem ht]
    exact I.add_pow_mem_of_pow_mem_of_le (hx t) ih (by omega)

open MvPolynomial

variable {T I J K : Type*} [Fintype T] [Fintype I] [CommSemiring K]

/-- Fold a retraction with cap two on repeated rows back to
the original matrix. -/
theorem foldRetraction (A : I → J → K) {D q : ℕ}
    (r : LineRetraction (fun i : T × I ↦ A i.2) D 2)
    (hq : q = Fintype.card T + 1) :
    Nonempty (LineRetraction A D q) := by
  let Y (i : I) : MvPolynomial (T × I) K := ∑ t, X (t, i)
  have hY (i) : IsWeightedHomogeneous (fun _ ↦ (1 : ℕ)) (Y i) 1 :=
    IsWeightedHomogeneous.sum _ _ _ fun t _ ↦
      isWeightedHomogeneous_X K (fun _ ↦ 1) (t, i)
  refine ⟨⟨r.L.comp (aeval Y).toLinearMap, ?_, ?_, ?_, ?_⟩⟩
  · change r.L (aeval Y 1) = _
    rw [_root_.map_one, r.one]
  · intro g d hg
    exact r.homog (Homogeneous.aeval hg hY)
  · intro j g d hg hd
    have he : aeval Y (linForm A j) = linForm (fun i : T × I ↦ A i.2) j := by
      simp only [linForm, map_sum, map_smul, aeval_X, Y, Finset.smul_sum]
      rw [Fintype.sum_prod_type_right]
    change r.L (aeval Y (linForm A j * g)) = _
    rw [map_mul (aeval Y), he]
    exact r.intertwines j (Homogeneous.aeval hg hY) hd
  · intro i g
    change r.L (aeval Y (X i ^ q * g)) = 0
    rw [map_mul (aeval Y), map_pow, aeval_X, hq]
    let B := annihilator r.L.toAddMonoidHom
    have hmem := sum_pow_mem B (fun t ↦ X (t, i)) (fun t ↦ r.kill (t, i)) Finset.univ
    exact hmem _

end OAI.NumberTheory.ABC.Polar
end

section
-- module Solutions.OAIQ845VU.ABC_Polar_LinearCube
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Lowering and raising operators on the Boolean cube

Basic operator calculus for our variant of the final step of §5.
A point of the cube is a finite set `s`. We think of a function on
the cube as a square-free array of coefficients. For each variable
we have lowering and raising operators. They commute across different
variables; within one variable the commutator is diagonal, acting
by a sign. We'll form linear combinations `down A j`, `up A j` of
these operators using the columns of the sign matrix `A`.
-/

section
namespace OAI.NumberTheory.ABC.Polar.Cube

variable {I J M : Type*}

variable [DecidableEq I] [AddCommGroup M]

lemma lower_apply (i : I) (v : Finset I → M) (s) :
    lower i v s = if i ∈ s then 0 else v (insert i s) :=
  rfl

lemma raise_apply (i : I) (v : Finset I → M) (s) :
    raise i v s = if i ∈ s then v (s.erase i) else 0 :=
  rfl

lemma lower_comm (i k : I) (v : Finset I → M) :
    lower i (lower k v) = lower k (lower i v) := by
  by_cases he : i = k
  · subst k; rfl
  ext s
  by_cases hi : i ∈ s <;> by_cases hk : k ∈ s <;>
    simp [lower_apply, hi, hk, he, Ne.symm he, Finset.insert_comm]

lemma lower_raise_comm {i k : I} (h : i ≠ k) (v : Finset I → M) :
    lower i (raise k v) = raise k (lower i v) := by
  ext s
  by_cases hi : i ∈ s <;> by_cases hk : k ∈ s <;>
    simp [lower_apply, raise_apply, hi, hk, h, h.symm, Finset.mem_erase,
      Finset.erase_insert_of_ne h]

lemma commutator (i : I) (v : Finset I → M) (s : Finset I) :
    lower i (raise i v) s - raise i (lower i v) s =
    (if i ∈ s then (-1 : ℤ) else 1) • v s := by
  by_cases hi : i ∈ s
  · simp [lower_apply, raise_apply, hi, Finset.insert_erase hi]
  · simp [lower_apply, raise_apply, hi, Finset.erase_insert hi]

variable [Fintype I]

variable (A : I → J → ℤ)

lemma down_apply (j : J) (v : Finset I → M) :
    down A j v = ∑ i, A i j • lower i v := rfl

lemma up_apply (j : J) (v : Finset I → M) :
    up A j v = ∑ i, A i j • raise i v := rfl

lemma down_apply_apply (j : J) (v : Finset I → M) (s : Finset I) :
    down A j v s = ∑ i, A i j • (if i ∈ s then 0 else v (insert i s)) := by
  simp [down_apply, Finset.sum_apply, lower_apply]

lemma up_apply_apply (j : J) (v : Finset I → M) (s : Finset I) :
    up A j v s = ∑ i, A i j • (if i ∈ s then v (s.erase i) else 0) := by
  simp [up_apply, Finset.sum_apply, raise_apply]

lemma map_down {N H : Type*} [AddCommGroup N] [FunLike H M N] [AddMonoidHomClass H M N]
    (f : H) (j : J) (v : Finset I → M) (s : Finset I) :
    f (down A j v s) = down A j (fun t ↦ f (v t)) s := by
  simp [down_apply_apply, apply_ite f]

lemma map_up {N H : Type*} [AddCommGroup N] [FunLike H M N] [AddMonoidHomClass H M N]
    (f : H) (j : J) (v : Finset I → M) (s : Finset I) :
    f (up A j v s) = up A j (fun t ↦ f (v t)) s := by
  simp [up_apply_apply]

lemma down_congr (j : J) (s : Finset I) {v w : Finset I → M}
    (h : ∀ t, t.card = s.card + 1 → v t = w t) :
    down A j v s = down A j w s := by
  rw [down_apply_apply, down_apply_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split
  · rfl
  · rename_i hi
    rw [h _ (Finset.card_insert_of_notMem hi)]

lemma down_zero (j : J) (s : Finset I) {v : Finset I → M}
    (h : ∀ t, t.card = s.card + 1 → v t = 0) :
    down A j v s = 0 := by
  rw [down_congr A j s (w := 0) h, map_zero, Pi.zero_apply]

lemma pure_down {d : ℕ} (j : J) {v : Finset I → M} (h : Pure (d + 1) v) :
    Pure d (down A j v) :=
  fun s hs ↦ down_zero A j s fun t ht ↦ h t (by omega)

lemma pure_up {d : ℕ} (j : J) {v : Finset I → M} (h : Pure d v) :
    Pure (d + 1) (up A j v) := by
  intro s hs
  rw [up_apply_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  split
  · rename_i hi
    have hcard := Finset.card_erase_add_one hi
    rw [h _ (by omega), smul_zero]
  · exact smul_zero _

lemma down_comm (j l : J) (v : Finset I → M) :
    down A j (down A l v) = down A l (down A j v) := by
  simp only [down_apply, map_sum, map_zsmul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lower_comm, smul_comm]

lemma down_raise (j : J) (i : I) (v : Finset I → M) (s : Finset I) :
    down A j (raise i v) s - raise i (down A j v) s =
      A i j • (if i ∈ s then (-1 : ℤ) else 1) • v s := by
  simp only [down_apply, map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply]
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [← smul_sub, commutator]
  · intro k _ hk
    rw [lower_raise_comm hk, sub_self]

lemma down_up (j l : J) (v : Finset I → M) (s : Finset I) :
    down A j (up A l v) s - up A l (down A j v) s =
      ∑ i, A i l • A i j • (if i ∈ s then (-1 : ℤ) else 1) • v s := by
  simp only [up_apply, map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← smul_sub, down_raise]

end OAI.NumberTheory.ABC.Polar.Cube
end
end

section
-- module Solutions.OAIQ845VU.ABC_Polar_LinearLaplacian
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Koszul positivity

We work in what amounts to the *dual* Koszul complex for the column
linear forms, with a scalar function on the cube as a 0-form and
its gradient given by applying `down` for each column.
For a closed 1-form in homogeneous degree small compared to the
number of rows, we prove that vanishing of its Laplacian implies
that it is zero. We only need degree one of the complex, and carry
out the Laplacian calculation just on closed 1-forms.
-/

namespace OAI.NumberTheory.ABC.Polar.Cube
open Fintype

variable {I J : Type*} [Fintype I] [DecidableEq I]

private theorem raise_adjoint (i : I) (v w : Finset I → ℝ) :
    v ⬝ᵥ raise i w = lower i v ⬝ᵥ w := by
  simp only [dotProduct, raise_apply, lower_apply, ite_mul, mul_ite, mul_zero, zero_mul]
  rw [Finset.sum_ite, Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const_zero,
    add_zero, zero_add]
  refine Finset.sum_bij' (fun s _ ↦ s.erase i) (fun s _ ↦ insert i s)
    (by simp) (by simp) ?_ ?_ ?_
  · exact fun _ hs ↦ Finset.insert_erase (Finset.mem_filter.mp hs).2
  · exact fun _ hs ↦ Finset.erase_insert (Finset.mem_filter.mp hs).2
  · intro s hs
    rw [Finset.insert_erase (Finset.mem_filter.mp hs).2]

variable (A : I → J → ℤ)

private theorem up_adjoint (j : J) (v w : Finset I → ℝ) :
    v ⬝ᵥ up A j w = down A j v ⬝ᵥ w := by
  simp only [up_apply, down_apply, dotProduct_sum, sum_dotProduct, dotProduct_smul,
    smul_dotProduct, raise_adjoint]

variable [Fintype J]

private theorem Q_zero (s : Finset I) : Q A s 0 = 0 := by simp [Q]

/-- The sum of the commutator quadratic forms over the cube is also
the pairing of the 1-form with the commutators. -/
private theorem sum_Q (y : J → Finset I → ℝ) :
    ∑ s, Q A s (fun j ↦ y j s) =
      ∑ j, ∑ l, y j ⬝ᵥ (down A j (up A l (y l)) - up A l (down A j (y l))) := by
  unfold dotProduct
  simp only [Pi.sub_apply, down_up]
  -- Put RHS sums in the order s,j,l,i
  simp_rw [Finset.mul_sum]
  conv => rhs; arg 2; ext; rw [Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  -- also i before j,l
  conv => rhs; arg 2; ext; rw [Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  unfold Q
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [pow_two, Finset.sum_mul_sum, Finset.smul_sum, zsmul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ac_rfl

/-- A closed 1-form is annihilated by `d*d`; its Laplacian is thus
just the gradient of its formal divergence. The divergence here means
the *adjoint* of the gradient (no minus sign). -/
private theorem laplacian (y : J → Finset I → ℝ)
    (hc : ∀ j l, down A j (y l) = down A l (y j)) :
    ∑ j, y j ⬝ᵥ down A j (∑ l, up A l (y l)) =
      (∑ s, Q A s (fun j ↦ y j s)) +
      ∑ j, ∑ l, down A l (y j) ⬝ᵥ down A l (y j) := by
  rw [sum_Q]
  simp only [map_sum, dotProduct_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [dotProduct_sub, up_adjoint, hc j l, sub_add_cancel]

/-- Commutator positivity. Use the second moment for the uniform-sign
part and the fourth moment to control exceptions. -/
private theorem Q_pos [Nonempty I] (h : Moments A) (s : Finset I)
    (hs : 100 * s.card ≤ card I) (v : J → ℝ) (hv : v ≠ 0) :
    0 < Q A s v := by
  let b := ∑ j, v j ^ 2
  let x i := ∑ j, (A i j : ℝ) * v j
  have hb : 0 < b := by
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra! hz
      exact hv (funext hz)
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hj⟩
  have hsum :
      (10 * b * ∑ i, x i ^ 2) - (∑ i, x i ^ 4) -
        (∑ i, if i ∈ s then 100 * b ^ 2 else (0 : ℝ)) ≤
      10 * b * Q A s v := by
    change _ ≤ 10 * b * ∑ i, (if i ∈ s then (-1 : ℤ) else 1) • x i ^ 2
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    conv => rhs; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split
    · rw [neg_smul, one_smul]
      linear_combination sq_nonneg (10 * b - x i ^ 2)
    · rw [one_smul]
      linear_combination sq_nonneg (x i ^ 2)
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, show (∑ i, x i ^ 2) = card I * b from h.second v] at hsum
  have hcard : 100 * (s.card : ℝ) ≤ card I := by exact_mod_cast hs
  have h4 : (∑ i, x i ^ 4) ≤ 3 * (card I : ℝ) * b ^ 2 := h.fourth v
  apply pos_of_mul_pos_right _ (show 0 ≤ 10 * b by positivity)
  have hp : 0 < 6 * (card I : ℝ) * b ^ 2 := by positivity
  linear_combination hsum + h4 + b ^ 2 * hcard + hp

/-- Laplacian injectivity on closed 1-forms supported on a low layer. -/
theorem harmonic [Nonempty I] (h : Moments A) {d : ℕ} (hd : 100 * d ≤ card I)
    (y : J → Finset I → ℝ) (hy : ∀ j, Pure d (y j))
    (hc : ∀ j l, down A j (y l) = down A l (y j))
    (hz : ∀ j, down A j (∑ l, up A l (y l)) = 0) : y = 0 := by
  let z (s : Finset I) : J → ℝ := fun j ↦ y j s
  have pos (s) (hs : z s ≠ 0) : 0 < Q A s (z s) := by
    have hs' : s.card = d := by
      by_contra hne
      exact hs (funext fun j ↦ hy j s hne)
    exact Q_pos A h s (hs'.symm ▸ hd) (z s) hs
  have nn (s) : 0 ≤ Q A s (z s) := by
    by_cases hs : z s = 0
    · rw [hs, Q_zero]
    · exact (pos s hs).le
  funext j s
  by_contra hne
  have hpos : 0 < ∑ t, Q A t (z t) := Finset.sum_pos' (fun t _ ↦ nn t)
    ⟨s, Finset.mem_univ s, pos s (fun h0 ↦ hne (congrFun h0 j))⟩
  suffices 0 < ∑ j, y j ⬝ᵥ down A j (∑ l, up A l (y l)) by
    simp [hz] at this
  rw [laplacian A y hc]
  exact add_pos_of_pos_of_nonneg hpos (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)

end OAI.NumberTheory.ABC.Polar.Cube
end

section
-- module Solutions.OAIQ845VU.ABC_Polar_LinearPotential
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Koszul exactness in degree one

We'll solve Dⱼ v = yⱼ (where Dⱼ is `down A j`) simultaneously
for all j, working in a finite-dimensional rational vector space.
Here y is a closed 1-form, i.e. satisfies the compatibility
conditions Dⱼ yₗ = Dₗ yⱼ, supported on one low layer of the cube.
By Laplacian positivity, the map from closed 1-forms to closed
1-forms given by divergence followed by gradient is injective.
Thus it's surjective and we can integrate y to v.
-/

namespace OAI.NumberTheory.ABC.Polar.Cube

variable {I J M : Type*} [Fintype I] [DecidableEq I] [AddCommGroup M]
variable (A : I → J → ℤ)

variable [Fintype J]

private lemma pure_divergence {d : ℕ} {y : J → Finset I → M} (hy : ∀ j, Pure d (y j)) :
    Pure (d + 1) (divergence A y) := by
  intro s hs
  change (∑ l, up A l (y l)) s = 0
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun l _ ↦ pure_up A l (hy l) s hs

private lemma map_divergence {N : Type*} [AddCommGroup N] (f : M →+ N)
    (y : J → Finset I → M) (s : Finset I) :
    f (divergence A y s) = divergence A (fun l t ↦ f (y l t)) s := by
  simp [divergence, Finset.sum_apply, map_up]

variable [Module ℚ M]

private lemma closed_lap {d : ℕ} (y : J → Finset I → M) (hy : y ∈ closed A d) :
    lap A y ∈ closed A d :=
  ⟨fun j ↦ pure_down A j (pure_divergence A hy.1), fun j l ↦ down_comm A j l _⟩

variable [Nonempty I]

private lemma injective_lap (h : Moments A) {d : ℕ} (hd : 100 * d ≤ Fintype.card I)
    (y : J → Finset I → M) (hy : y ∈ closed A d) (hz : lap A y = 0) : y = 0 := by
  funext j s
  change y j s = 0
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro φ
  -- Reduce to the real result via an arbitrary dual vector.
  let f : M →+ ℝ := (Rat.castHom ℝ).toAddMonoidHom.comp φ.toAddMonoidHom
  let x l t := f (y l t)
  have hx : x = 0 := by
    apply harmonic A h hd
    · intro l t ht
      exact show f (y l t) = 0 from (congrArg f (hy.1 l t ht)).trans (map_zero _)
    · intro i l
      funext t
      dsimp only [x]
      rw [← map_down, ← map_down, hy.2]
    · intro i
      funext t
      change down A i (divergence A x) t = 0
      have hdiv : divergence A x = fun u ↦ f (divergence A y u) :=
        funext fun _ ↦ (map_divergence A f y _).symm
      rw [hdiv, ← map_down]
      change f (lap A y i t) = 0
      rw [hz]
      exact map_zero _
  exact (Rat.castHom ℝ).injective (by rw [map_zero]; exact congrFun (congrFun hx j) s)

/-- Integrate a closed, homogeneous, low-degree 1-form. -/
theorem potential [FiniteDimensional ℚ M] (h : Moments A)
    {d : ℕ} (hd : 100 * d ≤ Fintype.card I)
    (y : J → Finset I → M) (hp : ∀ j, Pure d (y j))
    (hc : ∀ j l, down A j (y l) = down A l (y j)) :
    ∃ v, Pure (d + 1) v ∧ ∀ j, down A j v = y j := by
  let S := closed (M := M) A d
  let T : S →ₗ[ℚ] S := (lap A).toRatLinearMap.restrict (closed_lap A)
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact Subtype.ext (injective_lap A h hd x.val x.property (congrArg Subtype.val hx))
  obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective hinj ⟨y, hp, hc⟩
  exact ⟨divergence A x.val, pure_divergence A x.property.1,
    fun j ↦ congrFun (congrArg Subtype.val hx) j⟩

end OAI.NumberTheory.ABC.Polar.Cube
end

section
-- module Solutions.OAIQ845VU.ABC_Polar_LinearRecurrence
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Square-free retraction recurrence over ℚ

Construct the images of square-free monomials, layer by layer. If
`w(s)` is the image of the monomial for `s`, we need
(Dⱼ w)(s) = Xⱼ w(s) by the square-zero relations on the channel
generators. Knowing this through the previous layer means the desired
right sides on the next layer form a closed 1-form. Integrate.
-/

namespace OAI.NumberTheory.ABC.Polar.Cube

open MvPolynomial

variable {I J : Type*} [Fintype I] [DecidableEq I]

variable [Nonempty I] [Fintype J] {A : I → J → ℤ}

private theorem nextLayer (h : Moments A) {d : ℕ} (hd : 100 * d ≤ Fintype.card I)
    {w : Finset I → MvPolynomial J ℚ} (hw : Solves A d w) :
    ∃ v : Finset I → MvPolynomial J ℚ,
      (∀ s, (v s).IsHomogeneous (d + 1)) ∧
      (∀ j s, s.card = d → down A j v s = X j * w s) := by
  let H := homogeneousSubmodule J ℚ (d + 1)
  have : FiniteDimensional ℚ H := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg ..)
  let u j (s : Finset I) := if s.card = d then X j * w s else 0
  have hu j s : (u j s).IsHomogeneous (d + 1) := by
    dsimp only [u]
    split
    · rename_i hs
      rw [add_comm, ← hs]
      exact (isHomogeneous_X ℚ j).mul (hw.homog s)
    · exact isHomogeneous_zero ..
  let y (j : J) (s : Finset I) : H := ⟨u j s, hu j s⟩
  have hyp (j : J) : Pure d (y j) := fun _ hs ↦ Subtype.ext (ite_eq_right hs)
  have hy (j l : J) (s : Finset I) (hs : s.card + 1 = d) :
      H.subtype (down A j (y l) s) = X l * (X j * w s) := by
    rw [map_down, ← hw.equation j s (by omega)]
    change down A j (u l) s = AddMonoidHom.mulLeft (X l) (down A j w s)
    rw [map_down]
    exact down_congr A j s fun _ ht ↦ ite_eq_left (ht.trans hs)
  have hyc (j l : J) : down A j (y l) = down A l (y j) := by
    funext s
    by_cases hs : s.card + 1 = d
    · apply H.subtype_injective
      rw [hy j l s hs, hy l j s hs, mul_left_comm]
    · rw [down_zero A j s (fun _ ht ↦ hyp l _ (ht.symm ▸ hs)),
          down_zero A l s (fun _ ht ↦ hyp j _ (ht.symm ▸ hs))]
  obtain ⟨v, _, hv⟩ := potential A h hd y hyp hyc
  refine ⟨fun s ↦ H.subtype (v s), fun s ↦ (v s).property, ?_⟩
  intro j s hs
  rw [← map_down, hv]
  exact ite_eq_left hs

/-- The square-free recurrence has a normalized solution over ℚ. -/
theorem recurrence_rat (h : Moments A) (D : ℕ) (hD : 100 * D ≤ Fintype.card I) :
    ∃ w : Finset I → MvPolynomial J ℚ, Solves A D w ∧ w ∅ = 1 := by
  induction D with
  | zero =>
    refine ⟨fun s ↦ if s.card = 0 then 1 else 0, ⟨?_, by simp⟩, ite_eq_left rfl⟩
    intro s
    split
    · rename_i hs
      rw [hs]
      exact isHomogeneous_one ..
    · exact isHomogeneous_zero ..
  | succ d ih =>
    have hd : 100 * d ≤ Fintype.card I := by omega
    obtain ⟨w, hw, hw0⟩ := ih hd
    obtain ⟨v, hvh, hv⟩ := nextLayer h hd hw
    let r (s : Finset I) := if s.card = d + 1 then v s else w s
    refine ⟨r, ⟨?_, ?_⟩, by simp [r, hw0]⟩
    · intro s
      dsimp only [r]
      split
      · rename_i hs
        rw [hs]
        exact hvh s
      · exact hw.homog s
    · intro j s hs
      rw [show r s = w s from ite_eq_right (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | hs
      · rw [← hw.equation j s hs]
        exact down_congr A j s fun _ ht ↦ ite_eq_right (by omega)
      · rw [← hv j s hs]
        exact down_congr A j s fun _ ht ↦ ite_eq_left (by omega)

end OAI.NumberTheory.ABC.Polar.Cube
end

section
-- module Solutions.OAIQ845VU.ABC_Polar_LinearReduction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reduction of square-free solutions

For a fixed rational solution, clear denominators in the finitely
many polynomials `w(s)` and reduce modulo any prime not dividing
the denominator.
-/

namespace OAI.NumberTheory.ABC.Polar.Cube

open MvPolynomial

variable {I J : Type*} [Fintype I] [DecidableEq I] {A : I → J → ℤ} {D : ℕ}

section
variable {K L : Type*} [CommRing K] [CommRing L] {w : Finset I → MvPolynomial J K}

private lemma Solves.scale (hw : Solves A D w) (a : K) :
    Solves A D (fun s ↦ C a * w s) where
  homog s := (hw.homog s).C_mul _
  equation j s hs := by
    have h := map_down A (AddMonoidHom.mulLeft (C a)) j w s
    rw [hw.equation j s hs] at h
    exact h.symm.trans (mul_left_comm _ _ _)

private lemma Solves.reduce (hw : Solves A D w) (f : K →+* L) :
    Solves A D (fun s ↦ map f (w s)) where
  homog s := (hw.homog s).map f
  equation j s hs := by
    rw [← map_down, hw.equation j s hs, _root_.map_mul, map_X]

private lemma Solves.reflect {f : K →+* L} (hf : Function.Injective f)
    (hw : Solves A D (fun s ↦ map f (w s))) :
    Solves A D w where
  homog s := IsHomogeneous.of_map hf (hw.homog s)
  equation j s hs := by
    apply map_injective f hf
    rw [map_down, hw.equation j s hs, _root_.map_mul, map_X]

end

open Filter

/-- Normalized solutions over all sufficiently large prime fields. -/
theorem recurrence_mod [Nonempty I] [Fintype J] (h : Moments A)
    (D : ℕ) (hD : 100 * D ≤ Fintype.card I) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      ∃ w : Finset I → MvPolynomial J (ZMod p), Solves A D w ∧ w ∅ = 1 := by
  obtain ⟨w, hw, hw0⟩ := recurrence_rat h D hD
  obtain ⟨d, hd, v, heq⟩ := clear w
  have hinj : Function.Injective (algebraMap ℤ ℚ) := Int.cast_injective
  have hv : Solves A D v := by
    apply Solves.reflect hinj
    rw [heq]
    exact hw.scale d
  have hv0 : v ∅ = C d := by
    apply map_injective _ hinj
    rw [map_C]
    exact (congrFun heq ∅).trans (by rw [hw0, mul_one]; rfl)
  filter_upwards [eventually_gt_atTop d.natAbs] with p hp
  intro _
  have hdp : (d : ZMod p) ≠ 0 := by
    intro hz
    have hdiv := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hz)
    rw [Int.natAbs_natCast] at hdiv
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hdiv).not_gt hp
  refine ⟨_, (hv.reduce (algebraMap ℤ (ZMod p))).scale (d : ZMod p)⁻¹, ?_⟩
  rw [hv0, map_C, ← _root_.map_mul]
  change C ((d : ZMod p)⁻¹ * (d : ZMod p)) = _
  simp [hdp]

end OAI.NumberTheory.ABC.Polar.Cube
end

section
-- module Solutions.OAIQ845VU.ABC_Polar_LinearSquare
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Retraction in the square-free case

Convert a solution of the cube recurrence into a linear retraction
with variable caps two.
-/

namespace OAI.NumberTheory.ABC.Polar.Cube

open MvPolynomial

noncomputable section

variable {I J K : Type*} [Fintype I] [CommRing K]

section Basis

variable (w : Finset I → MvPolynomial J K)

private theorem extend_monomial (m : I →₀ ℕ) (a : K) :
    extend w (monomial m a) = a • val w m := by
  have he : monomial m a = a • basisMonomials I K m := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [he, map_smul, extend, Module.Basis.constr_basis]

private theorem extend_one : extend w 1 = w ∅ := by
  rw [show (1 : MvPolynomial I K) = monomial 0 1 from rfl, extend_monomial]
  simp [val]

private theorem extend_kill (i : I) (g : MvPolynomial I K) :
    extend w (X i ^ 2 * g) = 0 := by
  induction g using induction_on' with
  | add p q hp hq => rw [mul_add, map_add, hp, hq, add_zero]
  | monomial m a =>
    have h : ¬ ∀ j, (m + Finsupp.single i 2 : I →₀ ℕ) j ≤ 1 := by
      intro h
      specialize h i
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h
      omega
    rw [mul_comm, ← monomial_add_single, extend_monomial, val, ite_eq_right h, smul_zero]

variable [DecidableEq I]

private theorem val_succ (i : I) (m : I →₀ ℕ) :
    val w (m + Finsupp.single i 1) = if ∀ k, m k ≤ 1 then
      (if i ∈ m.support then 0 else w (insert i m.support)) else 0 := by
  have h : (∀ k, (m + Finsupp.single i 1 : I →₀ ℕ) k ≤ 1) ↔ (∀ k, m k ≤ 1) ∧ i ∉ m.support := by
    simp only [Finsupp.add_apply, Finsupp.mem_support_iff, not_not]
    constructor
    · intro h
      refine ⟨fun k ↦ le_trans (Nat.le_add_right ..) (h k), ?_⟩
      simpa using h i
    · rintro ⟨h, hi⟩ k
      by_cases hik : i = k
      · subst k; simp [hi]
      · simpa [Finsupp.single_apply, hik] using h k
  simp only [val, h, ite_and]
  rw [Finsupp.support_add_eq_union, Finsupp.support_single _ one_ne_zero]
  simp

end Basis

omit [Fintype I] in
private theorem card_eq {m : I →₀ ℕ} (hm : ∀ i, m i ≤ 1) :
    m.support.card = Finsupp.weight (fun _ ↦ (1 : ℕ)) m := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  have h : m i = 1 := le_antisymm (hm i)
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
  rw [h, one_smul]

variable [DecidableEq I] {A : I → J → ℤ} {D : ℕ} {w : Finset I → MvPolynomial J K}

private theorem extend_homog (hw : Solves A D w) {g : MvPolynomial I K} {d : ℕ}
    (hg : IsWeightedHomogeneous (fun _ ↦ 1) g d) :
    IsWeightedHomogeneous (fun _ ↦ 1) (extend w g) d := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero ..
  | add _ _ _ _ hp hq => rw [map_add]; exact hp.add hq
  | monomial m a hm =>
    rw [extend_monomial]
    apply Homogeneous.smul
    unfold val
    split
    · rename_i hs
      rw [← hm, ← card_eq hs]
      exact hw.homog _
    · exact isWeightedHomogeneous_zero ..

private theorem val_equation (hw : Solves A D w) (j : J) (m : I →₀ ℕ)
    (hm : Finsupp.weight (fun _ ↦ (1 : ℕ)) m < D) :
    ∑ i, A i j • val w (m + Finsupp.single i 1) = X j * val w m := by
  simp only [val_succ]
  conv => rhs; unfold val
  by_cases hs : ∀ i, m i ≤ 1
  · simp only [ite_eq_left hs]
    rw [← down_apply_apply, hw.equation j _ (by rwa [card_eq hs])]
  · simp only [ite_eq_right hs, smul_zero, mul_zero, Finset.sum_const_zero]

private theorem extend_intertwines (hw : Solves A D w)
    (j : J) {g : MvPolynomial I K} {d : ℕ}
    (hg : IsWeightedHomogeneous (fun _ ↦ 1) g d)
    (hd : 1 + d ≤ D) :
    extend w (linForm (fun i j ↦ (A i j : K)) j * g) = X j * extend w g := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ hp hq => rw [mul_add, map_add, hp, hq, map_add, mul_add]
  | monomial m a hm =>
    rw [linForm, Finset.sum_mul, map_sum]
    rw [extend_monomial, mul_smul_comm, ← val_equation hw j m (by omega),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_mul_assoc, map_smul, Int.cast_smul_eq_zsmul, smul_comm a,
      mul_comm, ← pow_one (X i : MvPolynomial I K), ← monomial_add_single,
      extend_monomial]

/-- Square-free solutions yield linear retractions with cap two. -/
theorem square (hw : Solves A D w) (hw0 : w ∅ = 1) :
    Nonempty (LineRetraction (fun i j ↦ (A i j : K)) D 2) :=
  ⟨{ L := extend w
     one := (extend_one w).trans hw0
     homog := extend_homog hw
     intertwines := extend_intertwines hw
     kill := extend_kill w }⟩

end

end OAI.NumberTheory.ABC.Polar.Cube
end

section
-- module Solutions.OAIQ845VU.ABC_Polar_Repeat
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Repeating rows preserves the moment conditions.
-/

section
namespace OAI.NumberTheory.ABC.Polar

open Fintype

variable {I J T : Type*} [Fintype I] [Fintype J] [Fintype T] {A : I → J → ℤ}

lemma Moments.reindex (h : Moments A) (e : T ≃ I) : Moments (fun t ↦ A (e t)) where
  second v := by
    rw [card_congr e, ← h.second]
    exact e.sum_comp (fun i ↦ (∑ j, (A i j : ℝ) * v j) ^ 2)
  fourth v := by
    rw [card_congr e]
    exact (e.sum_comp (fun i ↦ (∑ j, (A i j : ℝ) * v j) ^ 4)).le.trans (h.fourth v)

lemma Moments.replicate (h : Moments A) : Moments (fun i : T × I ↦ A i.2) where
  second v := by
    rw [sum_prod_type]
    simp only [h.second, Finset.sum_const, Finset.card_univ, card_prod, nsmul_eq_mul,
      Nat.cast_mul]
    ring
  fourth v := by
    rw [sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, card_prod, nsmul_eq_mul, Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_left (h.fourth v) (Nat.cast_nonneg (card T))).trans_eq ?_
    ring

end OAI.NumberTheory.ABC.Polar
end
end

section
-- module Solutions.OAIQ845VU.ABC_Polar_Linear
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Linear retraction theorem
-/

namespace OAI.NumberTheory.ABC.Polar

open Fintype Filter

section Inverse

variable {I J : Type*} [Fintype I] [Fintype J] {A : I → J → ℤ}

private lemma polar_aux {f : I → ℝ} {g : I → ℝ} {v w : J → ℝ} {c : ℝ}
    (hfg : ∑ i, (f i + g i) ^ 2 = c * ∑ j, (v j + w j) ^ 2)
    (hf : ∑ i, f i ^ 2 = c * ∑ j, v j ^ 2)
    (hg : ∑ i, g i ^ 2 = c * ∑ j, w j ^ 2) :
    ∑ i, f i * g i = c * ∑ j, v j * w j := by
  simp only [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum] at hfg
  linear_combination hfg / 2 - hf / 2 - hg / 2

private lemma mixed (h : Moments A) (v w : J → ℝ) :
    ∑ i, (∑ j, (A i j : ℝ) * v j) * (∑ j, (A i j : ℝ) * w j) =
    (card I : ℝ) * ∑ j, v j * w j := by
  refine polar_aux ?_ (h.second v) (h.second w)
  simpa only [mul_add, Finset.sum_add_distrib] using h.second (fun j ↦ v j + w j)

variable [DecidableEq J]

private lemma orthogonal (h : Moments A) (j l : J) :
    ∑ i, A i j * A i l = (card I : ℤ) * if j = l then 1 else 0 := by
  apply (Int.cast_injective (α := ℝ))
  simpa [eq_comm (a := l) (b := j)] using
    mixed h (fun k ↦ if k = j then 1 else 0) (fun k ↦ if k = l then 1 else 0)

private lemma inverse [Nonempty I] (h : Moments A) (p : ℕ) [Fact p.Prime] (hp : card I < p) :
    ∃ b : J → I → ZMod p, ∀ j l,
      ∑ i, b j i * (A i l : ZMod p) = if j = l then 1 else 0 := by
  have hi : (card I : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp
      (fun hd ↦ hp.not_ge (Nat.le_of_dvd Fintype.card_pos hd))
  refine ⟨fun j i ↦ (card I : ZMod p)⁻¹ * A i j, fun j l ↦ ?_⟩
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [inv_mul_eq_iff_eq_mul₀ hi]
  simpa using congrArg (fun n : ℤ ↦ (n : ZMod p)) (orthogonal h j l)

end Inverse

/-- Linear retraction theorem. -/
theorem lineRetraction : LineRetractionStatement := by
  intro I J _ _ _ _ A h q hq
  classical
  let D := card I * q / 10000
  let T := Fin (q - 1)
  have : Nonempty T := ⟨⟨0, by omega⟩⟩
  have ht : q = card T + 1 := by
    rw [show card T = q - 1 from Fintype.card_fin _]
    omega
  have hD : 100 * D ≤ card (T × I) := by
    rw [card_prod]
    have hq' : q ≤ card T * 2 := by omega
    have hb : card I * q ≤ card T * card I * 2 :=
      calc
        _ ≤ card I * (card T * 2) := Nat.mul_le_mul_left _ hq'
        _ = _ := by ac_rfl
    unfold D
    omega
  filter_upwards [Cube.recurrence_mod h.replicate D hD,
    eventually_gt_atTop (card I)] with p hp hi
  intro _
  refine ⟨inverse h p hi, ?_⟩
  obtain ⟨w, hw, hw0⟩ := hp
  obtain ⟨r⟩ := Cube.square hw hw0
  exact foldRetraction _ r ht

end OAI.NumberTheory.ABC.Polar
end

section
-- module Solutions.OAIQ845VU.ABC_Polar_RetractionDigit
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Splicing two operators on polynomials, by digits

For positive t write a monomial uniquely as a low monomial (all exponents
<t) times a t-expanded monomial (all exponents divisible by t); think of
writing each exponent as low + t * high. Apply different rules on these
two factors, e.g. a substitution on the low part and a linear map on the
high part. We give the resulting linear map and investigate what is needed
for it to intertwine multiplication by a particular variable.

This is used in the triangular retraction proof in place of the digit
degeneration in §5 of the manuscript.
-/

section
noncomputable section
open MvPolynomial

namespace OAI.NumberTheory.ABC.Polar.Digit

variable {I J K : Type*} [CommSemiring K]

private lemma split {t : ℕ} (ht : 0 < t) (d : I →₀ ℕ) :
    ∃ l h, (∀ i, l i < t) ∧ d = l + t • h :=
  ⟨lo t d, hi t d, fun _ => Nat.mod_lt _ ht, by
    ext i; simp [lo, hi, Nat.mod_add_div]⟩

variable (t : ℕ) (u : I → MvPolynomial J K)
  (L : MvPolynomial I K →ₗ[K] MvPolynomial J K)

variable {t}

private lemma splice_monomial_one (ht : 0 < t) {l : I →₀ ℕ} (hl : ∀ i, l i < t) (h : I →₀ ℕ) :
    splice t u L (monomial (l + t • h) 1) =
      aeval u (monomial l (1 : K)) * expand t (L (monomial h 1)) := by
  have hlo : lo t (l + t • h) = l := by
    ext; simp [lo, Nat.mod_eq_of_lt (hl _)]
  have hhi : hi t (l + t • h) = h := by
    ext; simp [hi, Nat.add_mul_div_left _ _ ht, Nat.div_eq_of_lt (hl _)]
  rw [show monomial (l + t • h) (1 : K) = basisMonomials I K (l + t • h)
    by rw [coe_basisMonomials]]
  rw [splice, Module.Basis.constr_basis, hlo, hhi]

private lemma splice_monomial (ht : 0 < t) {l : I →₀ ℕ} (hl : ∀ i, l i < t)
    (h : I →₀ ℕ) (c : K) :
    splice t u L (monomial (l + t • h) c) =
      aeval u (monomial l (1 : K)) * expand t (L (monomial h c)) := by
  have hscale (d : I →₀ ℕ) : monomial d c = c • monomial d (1 : K) := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [hscale, map_smul, splice_monomial_one u L ht hl,
    hscale h, map_smul, map_smul, mul_smul_comm]

/-- Characterizing formula on products of low monomials and dilated polynomials. -/
lemma splice_mul_expand (ht : 0 < t) {l : I →₀ ℕ} (hl : ∀ i, l i < t)
    (g : MvPolynomial I K) :
    splice t u L (monomial l 1 * expand t g) =
      aeval u (monomial l (1 : K)) * expand t (L g) := by
  induction g using MvPolynomial.induction_on' with
  | monomial h c =>
    rw [expand_monomial, monomial_mul_monomial, one_mul, splice_monomial u L ht hl]
  | add _ _ ha hb => simp only [map_add, mul_add, ha, hb]

lemma splice_one (ht : 0 < t) (hL : L 1 = 1) :
    splice t u L 1 = 1 := by
  have h0 : monomial (0 : I →₀ ℕ) (1 : K) = 1 := rfl
  simpa only [h0, hL, map_one, one_mul] using
    splice_mul_expand u L ht (l := 0) (fun _ => ht) 1

private lemma monomial_split (l h : I →₀ ℕ) (c : K) :
    monomial (l + t • h) c = monomial l 1 * expand t (monomial h c) := by
  rw [expand_monomial, monomial_mul_monomial, one_mul]

/-- A kernel ideal for L dilates to one for the spliced operator. -/
lemma splice_kill (ht : 0 < t) {f : MvPolynomial I K}
    (hL : ∀ g, L (f * g) = 0) (g : MvPolynomial I K) :
    splice t u L (expand t f * g) = 0 := by
  induction g using MvPolynomial.induction_on' with
  | add _ _ ha hb => rw [mul_add, map_add, ha, hb, add_zero]
  | monomial d c =>
    obtain ⟨l, h, hl, rfl⟩ := split ht d
    rw [monomial_split, mul_left_comm, ← map_mul (expand t),
      splice_mul_expand u L ht hl, hL, map_zero, mul_zero]

variable {wI : I → ℕ} {wJ : J → ℕ}

private lemma expand_homog {g : MvPolynomial I K} {a : ℕ}
    (hg : IsWeightedHomogeneous wI g a) :
    IsWeightedHomogeneous wI (expand t g) (t * a) := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero ..
  | add _ _ _ _ hp hq => rw [map_add]; exact hp.add hq
  | monomial d r hd =>
    rw [expand_monomial]
    exact isWeightedHomogeneous_monomial _ _ _ (by rw [map_nsmul, hd, smul_eq_mul])

lemma splice_homog (ht : 0 < t) (hu : ∀ i, IsWeightedHomogeneous wJ (u i) (wI i))
    (hL : ∀ {f a}, IsWeightedHomogeneous wI f a → IsWeightedHomogeneous wJ (L f) a)
    {g : MvPolynomial I K} {b : ℕ} (hg : IsWeightedHomogeneous wI g b) :
    IsWeightedHomogeneous wJ (splice t u L g) b := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero ..
  | add _ _ _ _ hp hq => rw [map_add]; exact hp.add hq
  | monomial d r hd =>
    obtain ⟨l, h, hl, rfl⟩ := split ht d
    rw [splice_monomial u L ht hl, ← hd, map_add, map_nsmul, smul_eq_mul]
    exact (Homogeneous.aeval (isWeightedHomogeneous_monomial _ _ _ rfl) hu).mul
      (expand_homog (hL (isWeightedHomogeneous_monomial _ _ _ rfl)))

private lemma low_carry {l : I →₀ ℕ} (hl : ∀ i, l i < t) (i : I) :
    (∀ k, (l + Finsupp.single i 1 : I →₀ ℕ) k < t) ∨
      ∃ l' : I →₀ ℕ, (∀ k, l' k < t) ∧
        l + Finsupp.single i 1 = l' + Finsupp.single i t := by
  classical
  by_cases h : l i + 1 < t
  · left
    intro k
    by_cases hk : k = i
    · simpa [hk] using h
    · simpa [Finsupp.single_eq_of_ne hk] using hl k
  · right
    have h' : l i + 1 = t := by have := hl i; omega
    refine ⟨l.erase i, ?_, ?_⟩
    · intro k; rw [Finsupp.erase_apply]; split <;> have := hl k <;> omega
    · ext k
      by_cases hk : k = i
      · simp [hk, h']
      · simp [Finsupp.single_eq_of_ne hk, hk]

/-- Both rules must intertwine. For the high rule L, a degree
condition suffices, translating into an amplified degree cutoff. -/
lemma splice_X_mul (ht : 0 < t) {i : I} {j : J} (hu : u i = X j) {D : ℕ}
    (hL : ∀ {f a}, IsWeightedHomogeneous wI f a → wI i + a ≤ D →
      L (X i * f) = X j * L f)
    {g : MvPolynomial I K} {b : ℕ} (hg : IsWeightedHomogeneous wI g b)
    (hb : (wI i + b) / t ≤ D) :
    splice t u L (X i * g) = X j * splice t u L g := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ hp hq => rw [mul_add, map_add, hp, hq, map_add, mul_add]
  | monomial d r hd =>
    obtain ⟨l, h, hl, rfl⟩ := split ht d
    have hX : X i * monomial l (1 : K) = monomial (l + Finsupp.single i 1) 1 := by
      rw [monomial_add_single, pow_one, mul_comm]
    rw [monomial_split, splice_mul_expand u L ht hl, ← mul_assoc, ← mul_assoc,
      ← hu, ← aeval_X (R := K) u i, ← map_mul (aeval u), hX]
    rcases low_carry hl i with hlow | ⟨l', hl', he⟩
    · exact splice_mul_expand u L ht hlow _
    · have hw : wI i + Finsupp.weight wI h ≤ D := by
        apply le_trans _ hb
        rw [Nat.le_div_iff_mul_le ht, mul_comm, mul_add, ← hd, map_add, map_nsmul,
          smul_eq_mul, ← add_assoc]
        have hw := congrArg (Finsupp.weight wI) he
        simp only [map_add, Finsupp.weight_single, smul_eq_mul] at hw
        omega
      rw [he, monomial_add_single, ← expand_X, mul_assoc, ← map_mul (expand t),
        splice_mul_expand u L ht hl',
        hL (isWeightedHomogeneous_monomial _ _ _ rfl) hw,
        map_mul (expand t), expand_X, expand_X,
        map_mul (aeval u), map_pow, aeval_X, hu, mul_assoc]

end OAI.NumberTheory.ABC.Polar.Digit
end
end
end

section
-- module Solutions.OAIQ845VU.ABC_Polar_RetractionDilate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dilating a linear-form retraction

If L retracts the system of linear forms Aᵗx (mod p), with cap q, we
construct a retraction with caps and intertwining range scaled by t,
any power of p. Roughly, after a coordinate change to make these forms
coordinate variables, apply L on the t-th power subring; extend by a
simple substitution rule on the low-exponent part. `Digit.splice` and
`Digit.splice_X_mul` take care of the low digits and the carries.

Instead of completing the linearly independent forms to a basis, we use
the split embedding ψ(x)=x+Bᵗ(y−Aᵗx) into the ring on x,y (where BA=1).
This sends Aᵗx to y. The splitting π substitutes y→Aᵗx.

We keep weights as parameters in the downstream use but work in ordinary
degree here.
-/

noncomputable section
open MvPolynomial

namespace OAI.NumberTheory.ABC.Polar

variable {I J K : Type*} [Fintype I] [CommRing K]

lemma linForm_homog (A : I → J → K) (j : J) (w : ℕ) :
    IsWeightedHomogeneous (fun _ => w) (linForm A j) w :=
  IsWeightedHomogeneous.sum _ _ _ (fun _ _ => Homogeneous.smul (isWeightedHomogeneous_X ..) _)

namespace Split
open Sum

variable (A : I → J → K)

lemma π_inr (j : J) : π A (X (inr j)) = linForm A j := by simp [π]

lemma π_inl (g : MvPolynomial I K) : π A (rename inl g) = g := by
  have : (π A).comp (rename inl) = .id _ _ := by ext; simp [π]
  exact DFunLike.congr_fun this g

lemma π_homog {w n : ℕ} {g : MvPolynomial (I ⊕ J) K}
    (hg : IsWeightedHomogeneous (fun _ => w) g n) :
    IsWeightedHomogeneous (fun _ => w) (π A g) n := by
  apply Homogeneous.aeval hg
  rintro (i | j)
  · exact isWeightedHomogeneous_X ..
  · exact linForm_homog ..

lemma π_error (j : J) : π A (error A j) = 0 := by rw [error, map_sub, π_inr, π_inl, sub_self]

variable [Fintype J] (b : J → I → K)

lemma ψ_homog {w n : ℕ} {g : MvPolynomial I K}
    (hg : IsWeightedHomogeneous (fun _ => w) g n) :
    IsWeightedHomogeneous (fun _ => w) (ψ A b g) n := by
  apply Homogeneous.aeval hg
  intro i
  refine (isWeightedHomogeneous_X ..).add (IsWeightedHomogeneous.sum _ _ _ fun j _ => ?_)
  exact Homogeneous.smul (Homogeneous.sub (isWeightedHomogeneous_X ..)
    (Homogeneous.rename (linForm_homog A j w) (fun _ => rfl))) _

lemma ψ_X (i : I) : ψ A b (X i) = X (inl i) + ∑ j, b j i • error A j :=
  aeval_X _ _

lemma π_ψ (g : MvPolynomial I K) : π A (ψ A b g) = g := by
  have : (π A).comp (ψ A b) = .id _ _ := by
    ext i : 1
    rw [AlgHom.comp_apply, ψ_X, map_add, map_sum]
    simp only [map_smul, π_error, smul_zero, Finset.sum_const_zero, add_zero]
    simp [π]
  exact DFunLike.congr_fun this g

lemma ψ_form [DecidableEq J]
    (hb : ∀ j k, ∑ i, b j i * A i k = if j = k then 1 else 0) (j : J) :
    ψ A b (linForm A j) = X (inr j) := by
  have hb' (k : J) : ∑ i, A i j * b k i = if k = j then 1 else 0 := by
    rw [← hb]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [linForm, map_sum]
  simp only [map_smul, ψ_X, smul_add, Finset.smul_sum, smul_smul,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul, hb', ite_smul, error, linForm]

end Split

open _root_.OAI.NumberTheory.ABC.Polar.Split Sum

variable {p : ℕ} [Fact p.Prime]

private lemma expand_eq (k : ℕ) (f : MvPolynomial J (ZMod p)) :
    f ^ (p ^ k) = expand (p ^ k) f := by
  have h : iterateFrobenius (ZMod p) p k = RingHom.id _ := by exact Subsingleton.elim _ _
  rw [← map_iterateFrobenius_expand, h, map_id]

/--
Dilate a linear-form retraction by a power p^k, using a left inverse b of A.
-/
theorem LineRetraction.dilate [Fintype J] [DecidableEq J]
    {A : I → J → ZMod p} {d q : ℕ} (r : LineRetraction A d q)
    {b : J → I → ZMod p}
    (hb : ∀ j l, ∑ i, b j i * A i l = if j = l then 1 else 0)
    (k : ℕ) {D : ℕ} (hD : D / (p ^ k) ≤ d) :
    Nonempty (LineRetraction A D (q * p ^ k)) := by
  have ht : 0 < p ^ k := pow_pos (Fact.out (p := p.Prime)).pos _
  let L := r.L ∘ₗ (π A).toLinearMap
  let u : I ⊕ J → MvPolynomial J (ZMod p) := Sum.elim (fun _ => 0) X
  refine ⟨⟨Digit.splice (p ^ k) u L ∘ₗ (ψ A b).toLinearMap, ?_, ?_, ?_, ?_⟩⟩
  · change Digit.splice _ _ _ (ψ A b 1) = 1
    rw [map_one]
    apply Digit.splice_one u L ht
    change r.L (π A 1) = 1
    rw [map_one, r.one]
  · intro g n hg
    apply Digit.splice_homog u L ht _ _ (ψ_homog A b hg)
    · rintro (i | j)
      · exact isWeightedHomogeneous_zero ..
      · exact isWeightedHomogeneous_X ..
    · exact fun {_ _} hf => r.homog (π_homog A hf)
  · intro j g n hg hn
    change Digit.splice _ _ _ (ψ A b (linForm A j * g)) = _
    rw [map_mul (ψ A b), ψ_form A b hb]
    refine Digit.splice_X_mul u L ht rfl ?_ (ψ_homog A b hg)
      ((Nat.div_le_div_right hn).trans hD)
    intro f a hf ha
    change r.L (π A (X (inr j) * f)) = _
    rw [map_mul (π A), π_inr]
    exact r.intertwines j (π_homog A hf) ha
  · intro i g
    change Digit.splice _ _ _ (ψ A b (X i ^ (q * p ^ k) * g)) = 0
    rw [map_mul (ψ A b), pow_mul, map_pow (ψ A b), expand_eq]
    apply Digit.splice_kill u L ht
    intro h
    change r.L (π A (ψ A b (X i ^ q) * h)) = 0
    rw [map_mul (π A), π_ψ]
    exact r.kill i _

end OAI.NumberTheory.ABC.Polar
end
end

section
-- module Solutions.OAIQ845VU.ABC_Polar_RetractionExtend
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Extending a linear map to a larger variable set

Given an injection of index sets ι : I → Ω and a linear map
L : K[I] → K[Ω], let `extend ι L` apply L to each polynomial
coefficient in the outside variables, multiplying each result by
the corresponding outside monomial. We include lemmas about how
this interacts with gradings (including a scale factor between the
small and large variable sets).
-/

section
noncomputable section
open MvPolynomial

namespace OAI.NumberTheory.ABC.Polar.OpExtension
variable {I Ω K : Type*} [CommSemiring K]
local notation "S" => MvPolynomial I K
local notation "R" => MvPolynomial Ω K

open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight tmul_mul_tmul)
variable (ι : I → Ω) (L : MvPolynomial I K →ₗ[K] MvPolynomial Ω K)

private lemma separate_rename (hι : Function.Injective ι) (g : S) :
    separate (K := K) ι (rename ι g) = g ⊗ₜ[K] (1 : R) := by
  have : (separate (K := K) ι).comp (rename ι) = includeLeft := by
    ext i : 1
    rw [AlgHom.comp_apply, rename_X, separate, aeval_X, hι.extend_apply]
  exact DFunLike.congr_fun this g

private lemma separate_outside {h : R} (hh : h ∈ supported K (Set.range ι)ᶜ) :
    separate (K := K) ι h = (1 : S) ⊗ₜ[K] h := by
  let e := rename («R» := K) (Subtype.val : ↥((Set.range ι)ᶜ) → Ω)
  have : (separate ι).comp e = includeRight.comp e := by
    ext j : 1
    dsimp [e]
    rw [rename_X, separate, aeval_X, Function.extend_apply' _ _ _ j.property]
    rfl
  rw [supported_eq_range_rename] at hh
  obtain ⟨g, rfl⟩ := hh
  exact DFunLike.congr_fun this g

lemma extend_rename_mul (hι : Function.Injective ι) (g : S)
    {h : R} (hh : h ∈ supported K (Set.range ι)ᶜ) :
    extend ι L (rename ι g * h) = L g * h := by
  rw [extend, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    map_mul (separate ι), separate_rename ι hι, separate_outside ι hh,
    tmul_mul_tmul, mul_one, one_mul, TensorProduct.lift.tmul]
  rfl

lemma extend_one (hι : Function.Injective ι) (hL : L 1 = 1) :
    extend ι L 1 = 1 := by
  simpa only [map_one, hL, mul_one] using extend_rename_mul ι L hι 1 (one_mem _)

lemma extend_mul_outside {h : R} (hh : h ∈ supported K (Set.range ι)ᶜ) (f : R) :
    extend ι L (h * f) = h * extend ι L f := by
  simp only [extend, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    map_mul (separate ι), separate_outside ι hh]
  induction separate (K := K) ι f with
  | zero => first | simp | rfl
  | add _ _ ha hb => rw [mul_add, map_add, ha, hb, map_add, mul_add]
  | tmul g q =>
    rw [tmul_mul_tmul, one_mul, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    exact mul_left_comm (L g) h q

lemma extend_kill (hι : Function.Injective ι) {x : S}
    (hL : ∀ g, L (x * g) = 0) (f : R) :
    extend ι L (rename ι x * f) = 0 := by
  simp only [extend, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    map_mul (separate ι), separate_rename ι hι]
  induction separate (K := K) ι f with
  | zero => first | simp | rfl
  | add _ _ ha hb => rw [mul_add, map_add, ha, hb, add_zero]
  | tmul g q =>
    rw [tmul_mul_tmul, TensorProduct.lift.tmul]
    change L (x * g) * _ = _
    rw [hL, zero_mul]

variable {w : Ω → ℕ} {wi : I → ℕ} {s : ℕ}

/--
Induct on homogeneous f by reducing to products of slot and outside
polynomials; slot degree may be scaled.
-/
private lemma separate_induction (hscale : ∀ i, w (ι i) = s * wi i)
    (P : R → ℕ → Prop)
    (zero : ∀ n, P 0 n)
    (add : ∀ f g n, P f n → P g n → P (f + g) n)
    (mul : ∀ (g : S) a (h : R) b, IsWeightedHomogeneous wi g a →
      IsWeightedHomogeneous w h b → h ∈ supported K (Set.range ι)ᶜ →
      P (rename ι g * h) (s * a + b))
    {f : R} {n : ℕ} (hf : IsWeightedHomogeneous w f n) :
    P f n := by
  suffices ∀ (g : S) a (h : R) b, IsWeightedHomogeneous wi g a →
      IsWeightedHomogeneous w h b → h ∈ supported K (Set.range ι)ᶜ →
      P (f * (rename ι g * h)) (n + (s * a + b)) from by
    simpa using this 1 0 1 0 (isWeightedHomogeneous_one K wi)
      (isWeightedHomogeneous_one K w) (one_mem _)
  induction hf using Homogeneous.induction_on_C_add_X with
  | zero => intros; rw [zero_mul]; exact zero _
  | add _ _ _ _ _ hp hq =>
    intro g a h b hg hh hs
    rw [add_mul]
    exact add _ _ _ (hp _ _ _ _ hg hh hs) (hq _ _ _ _ hg hh hs)
  | C k =>
    intro g a h b hg hh hs
    simpa only [map_mul, rename_C, mul_assoc, zero_add] using
      mul _ _ _ _ (hg.C_mul k) hh hs
  | mul_X _ _ x _ hp =>
    intro g a h b hg hh hs
    rw [mul_assoc, add_assoc]
    by_cases hx : x ∈ Set.range ι
    · obtain ⟨i, rfl⟩ := hx
      rw [hscale, ← add_assoc (s * _), ← mul_add, ← rename_X (f := ι) i,
        ← mul_assoc (rename ι (X i)), ← map_mul]
      exact hp _ _ _ _ ((isWeightedHomogeneous_X ..).mul hg) hh hs
    · have hm : X x ∈ supported K (Set.range ι)ᶜ :=
        Algebra.subset_adjoin ⟨_, hx, rfl⟩
      rw [mul_left_comm (X x), add_left_comm (w x)]
      exact hp _ _ _ _ hg ((isWeightedHomogeneous_X ..).mul hh) (mul_mem hm hs)

lemma extend_homog (hι : Function.Injective ι)
    (hscale : ∀ i, w (ι i) = s * wi i)
    (hL : ∀ {g a}, IsWeightedHomogeneous wi g a → IsWeightedHomogeneous w (L g) (s * a))
    {f : R} {n : ℕ} (hf : IsWeightedHomogeneous w f n) :
    IsWeightedHomogeneous w (extend ι L f) n := by
  refine separate_induction ι hscale
    (fun f n => IsWeightedHomogeneous w (extend ι L f) n) ?_ ?_ ?_ hf
  · intro; rw [map_zero]; exact isWeightedHomogeneous_zero ..
  · intro _ _ _ hp hq; rw [map_add]; exact hp.add hq
  · intro _ _ _ _ hg hh hs
    rw [extend_rename_mul ι L hι _ hs]
    exact (hL hg).mul hh

lemma extend_intertwines (hι : Function.Injective ι)
    (hscale : ∀ i, w (ι i) = s * wi i)
    {x : S} {y : R} {f : R} {n : ℕ} (hf : IsWeightedHomogeneous w f n)
    (hL : ∀ {g a}, IsWeightedHomogeneous wi g a → s * a ≤ n → L (x * g) = y * L g) :
    extend ι L (rename ι x * f) = y * extend ι L f := by
  refine separate_induction ι hscale
    (fun f m => m ≤ n → extend ι L (rename ι x * f) = y * extend ι L f)
    ?_ ?_ ?_ hf le_rfl
  · simp
  · intro _ _ _ hp hq hm
    rw [mul_add, map_add, hp hm, hq hm, map_add, mul_add]
  · intro _ _ _ _ hg _ hs hm
    rw [← mul_assoc, ← map_mul, extend_rename_mul ι L hι _ hs,
      extend_rename_mul ι L hι _ hs, hL hg (by omega), mul_assoc]

end OAI.NumberTheory.ABC.Polar.OpExtension
end
end
end

section
-- module Solutions.OAIQ845VU.ABC_Polar_RetractionSlot
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Removing the perturbation at one generator weight

Suppose we have variables of various positive weights. Fix a slot of
variables all of the same weight s, and suppose M_j are linear forms
on that slot equipped with a retraction as in `LineRetraction`.
We also have polynomials E_j, perturbations of M_j by errors e_j
using variables outside the slot.

We get a linear **endomorphism** on the full polynomial ring that

* intertwines E_j with M_j,
* kills the slot powers targeted by the original retraction,
* commutes with multiplication by outside polynomials.

To build it, we apply the retraction to that slot, obtaining auxiliary
variables y_j, then substitute y_j → M_j − e_j.
-/

section
noncomputable section
open MvPolynomial

namespace OAI.NumberTheory.ABC.Polar

variable {I J Ω K : Type*} [CommRing K]

/-- Positive weights detect whether a homogeneous polynomial uses
a variable of weight at least the polynomial's degree: this can only
happen via that single monomial, at equality. -/
lemma supported_of_high_vars {w : Ω → ℕ} (hw : ∀ x, 0 < w x) {v : Set Ω}
    {g : MvPolynomial Ω K} {n : ℕ} (hg : IsWeightedHomogeneous w g n)
    (hv : ∀ x ∈ v, n ≤ w x)
    (hc : ∀ x ∈ v, n = w x → g.coeff (Finsupp.single x 1) = 0) :
    g ∈ supported K vᶜ := by
  rw [mem_supported]
  intro x hx hxv
  obtain ⟨d, hd, hdx⟩ := (mem_vars_iff_mem_support x).mp hx
  obtain ⟨a, rfl⟩ : ∃ a, d = Finsupp.single x 1 + a :=
    exists_add_of_le (Finsupp.single_le_iff.mpr
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hdx)))
  rw [mem_support_iff] at hd
  have h := hg hd
  rw [map_add, Finsupp.weight_single, one_smul] at h
  have h0 : Finsupp.weight w a = 0 := by have := hv x hxv; omega
  have ha : a = 0 := by
    have hw' := nonTorsionWeight_of (fun x => (hw x).ne')
    exact Finsupp.ext ((weightedDegree_eq_zero_iff hw').mp h0)
  rw [ha, add_zero] at hd
  exact hd (hc x hxv (by omega))

variable [Fintype I]

private lemma coeff_insert {ι : I → Ω} (hι : Function.Injective ι)
    (A : I → J → K) (i : I) (j : J) :
    (rename ι (linForm A j)).coeff (Finsupp.single (ι i) 1) = A i j := by
  classical
  simp [linForm, coeff_sum, coeff_smul, coeff_X, Finsupp.single_left_inj, hι.eq_iff]

open OpExtension

/-- A retraction for the linear forms yields an operator removing any
homogeneous perturbation fixing linear coefficients in this slot. -/
lemma slotOp_nonempty {ι : I → Ω} (hι : Function.Injective ι)
    {w : Ω → ℕ} (hw : ∀ x, 0 < w x) {s : ℕ} (hs : 0 < s)
    (hwι : ∀ i, w (ι i) = s)
    {A : I → J → K} {E : J → MvPolynomial Ω K}
    (hE : ∀ j, IsWeightedHomogeneous w (E j) s)
    (hA : ∀ i j, (E j).coeff (Finsupp.single (ι i) 1) = A i j)
    {D c : ℕ} (r : LineRetraction A (D / s) c) :
    Nonempty (SlotOp ι w s A E D c) := by
  let M (j) := rename ι (linForm A j)
  have hM (j) : IsWeightedHomogeneous w (M j) s :=
    Homogeneous.rename (linForm_homog A j s) hwι
  let e (j) := E j - M j
  have he (j) : IsWeightedHomogeneous w (e j) s := Homogeneous.sub (hE j) (hM j)
  have hout (j) : e j ∈ supported K (Set.range ι)ᶜ := by
    apply supported_of_high_vars hw (he j)
    · rintro _ ⟨i, rfl⟩; exact (hwι i).ge
    · rintro _ ⟨i, rfl⟩ _
      exact (coeff_sub _ _ _ _).trans (sub_eq_zero.mpr ((hA i j).trans
        (coeff_insert hι A i j).symm))
  let y (j) := M j - e j
  have hy (j) : IsWeightedHomogeneous w (y j) s := Homogeneous.sub (hM j) (he j)
  let L := (aeval y).toLinearMap ∘ₗ r.L
  have hscale (i) : w (ι i) = s * (fun _ : I => 1) i := by simp [hwι]
  refine ⟨⟨extend ι L, ?_, ?_, ?_, ?_, fun hh g => extend_mul_outside ι L hh g⟩⟩
  · apply extend_one ι L hι
    change aeval y (r.L 1) = _
    rw [r.one, map_one]
  · intro g n hg
    apply extend_homog ι L hι (wi := fun _ => 1) hscale _ hg
    intro f a hf
    have hre : IsWeightedHomogeneous (fun _ => s) (r.L f) (s * a) :=
      Homogeneous.reweight (r.homog hf) (AddMonoidHom.mulLeft s) (fun _ => (mul_one s).symm)
    exact Homogeneous.aeval hre hy
  · intro j g n hg hD
    have hlin : extend ι L (M j * g) = y j * extend ι L g := by
      apply extend_intertwines ι L hι (wi := fun _ => 1) hscale hg
      intro f a hf ha
      have hd : 1 + a ≤ D / s := (Nat.le_div_iff_mul_le hs).mpr (by
        rw [mul_comm, mul_add, mul_one]; omega)
      change aeval y (r.L _) = _
      rw [r.intertwines j hf hd, map_mul, aeval_X]
      rfl
    have heq : E j = M j + e j := (add_sub_cancel ..).symm
    have hye : y j + e j = M j := sub_add_cancel ..
    rw [heq, add_mul, map_add, hlin, extend_mul_outside ι L (hout j),
      ← add_mul, hye]
  · intro i g
    rw [← rename_X, ← map_pow]
    apply extend_kill ι L hι
    intro f
    change aeval y (r.L _) = _
    rw [r.kill, map_zero]

end OAI.NumberTheory.ABC.Polar
end
end
end

section
-- module Solutions.OAIQ845VU.ABC_Polar_RetractionTriangular
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open MvPolynomial

namespace OAI.NumberTheory.ABC.Polar
namespace Triangular

variable {I J : Type} [Fintype I] {p s : ℕ}

local notation "PI" => MvPolynomial (I × Fin s) (ZMod p)
local notation "PJ" => MvPolynomial (J × Fin s) (ZMod p)

variable (A : I → J → ZMod p)

variable (E : J × Fin s → MvPolynomial (I × Fin s) (ZMod p))

lemma start [Fintype J] [DecidableEq J]
    {b : J → I → ZMod p}
    (hb : ∀ j k, ∑ i, b j i * A i k = if j = k then 1 else 0)
    (D q : ℕ) :
    Nonempty (PartialRetraction A E D q 0) := by
  let y (x : I × Fin s) : PJ := ∑ j, b j x.1 • X (j, x.2)
  let φ : PI →ₐ[ZMod p] PJ := aeval y
  have hφ (x : J × Fin s) : φ (linear A x) = X x := by
    rcases x with ⟨k, h⟩
    have hb' (j : J) : ∑ i, A i k * b j i = if j = k then 1 else 0 := by
      rw [← hb]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    simp only [linear, linForm, φ, map_sum, map_smul, rename_X, aeval_X, y, slot,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp [← Finset.sum_smul, hb', ite_smul]
  refine ⟨⟨φ.toLinearMap, φ.map_one, ?_, ?_, ?_⟩⟩
  · intro g n hg
    apply Homogeneous.aeval hg
    intro i
    exact IsWeightedHomogeneous.sum _ _ _ fun _ _ =>
      Homogeneous.smul (isWeightedHomogeneous_X ..) _
  · intro x g n _ _
    change φ (_ * g) = X x * φ g
    rw [system, ite_eq_right (Nat.not_lt_zero _), map_mul, hφ]
  · intro x hx
    exact absurd hx (Nat.not_lt_zero _)

variable [Fact p.Prime]

omit [Fintype I] in
lemma outside_X (h : Fin s) (x : I × Fin s) (hx : x.2 ≠ h) :
    X x ∈ supported (ZMod p) (Set.range (slot h))ᶜ := by
  rw [X_mem_supported]
  rintro ⟨i, rfl⟩
  exact hx rfl

lemma outside_system
    (hE : ∀ x, IsWeightedHomogeneous (genWeight p) (E x) (genWeight p x))
    (h : Fin s) (x : J × Fin s) (hx : x.2 ≠ h) :
    system A E h.val x ∈ supported (ZMod p) (Set.range (slot h))ᶜ := by
  unfold system
  split
  · rename_i hlt
    have hw (i : I) : genWeight p x < genWeight p (slot h i) :=
      Nat.pow_lt_pow_right (Fact.out (p := p.Prime)).one_lt hlt
    apply supported_of_high_vars _ (hE x)
    · rintro _ ⟨i, rfl⟩; exact (hw i).le
    · rintro _ ⟨i, rfl⟩ heq; exact absurd heq (hw i).ne
    · intro; exact pow_pos (Fact.out (p := p.Prime)).pos _
  · simp only [linear, linForm, map_sum, map_smul, rename_X]
    exact sum_mem fun i _ => (supported _ _).smul_mem (outside_X h (slot x.2 i) hx) _

lemma step {D q : ℕ}
    (hE : ∀ x, IsWeightedHomogeneous (genWeight p) (E x) (genWeight p x))
    (h : Fin s) (r : PartialRetraction A E D q h.val)
    (op : SlotOp (slot h) (genWeight p) (p ^ h.val)
      A (fun j => E (j, h)) D (q * p ^ (s - 1 - h.val))) :
    Nonempty (PartialRetraction A E D q (h.val + 1)) := by
  refine ⟨⟨r.L ∘ₗ op.F, ?_, ?_, ?_, ?_⟩⟩
  · rw [LinearMap.comp_apply, op.one, r.one]
  · exact fun hg => r.homog (op.homog hg)
  · intro x g n hg hD
    suffices op.F (system A E (h.val + 1) x * g) = system A E h.val x * op.F g from by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, this,
        r.intertwines x (op.homog hg) hD]
    by_cases hx : x.2 = h
    · rcases x with ⟨j, h'⟩
      change h' = h at hx
      subst h'
      rw [system, ite_eq_left (Nat.lt_succ_self _), system, ite_eq_right (Nat.lt_irrefl _)]
      exact op.intertwines j hg hD
    · have hiff : x.2.val < h.val + 1 ↔ x.2.val < h.val := by omega
      have heq : system A E (h.val + 1) x = system A E h.val x := by
        simp only [system, hiff]
      rw [heq]
      exact op.outside (outside_system A E hE h x hx) g
  · intro x hx g
    rw [LinearMap.comp_apply]
    by_cases hxe : x.2 = h
    · rcases x with ⟨i, h'⟩
      change h' = h at hxe
      subst h'
      change r.L (op.F (X (slot h i) ^ (q * _) * g)) = 0
      rw [op.kill i g, map_zero]
    · rw [op.outside (pow_mem (outside_X h x hxe) _)]
      exact r.kill x (by omega) _

omit [Fact p.Prime] in
lemma finish {D q : ℕ} (r : PartialRetraction A E D q s) :
    Nonempty (TriRetraction E D q) := by
  refine ⟨⟨r.L, r.one, r.homog, ?_, fun x => r.kill x x.2.isLt⟩⟩
  intro x g n hg hD
  simpa only [system, ite_eq_left x.2.isLt] using r.intertwines x hg hD

end Triangular

/-- Triangular retraction from a linear-form retraction (§5). -/
theorem triRetraction_theorem : TriRetractionStatement := by
  intro I J _ _ _ p s d q D _ A b E hb hE hA r hD
  have build (m : ℕ) (hm : m ≤ s) :
      Nonempty (Triangular.PartialRetraction A E D q m) := by
    induction m with
    | zero => exact Triangular.start A E hb D q
    | succ m ih =>
      obtain ⟨r'⟩ := ih (by omega)
      let h : Fin s := ⟨m, hm⟩
      have hd : D / p ^ h.val / p ^ (s - 1 - h.val) ≤ d := by
        rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le
          (show h.val ≤ s - 1 by omega)]
        exact hD
      obtain ⟨rh⟩ := r.dilate hb _ hd
      have hι : Function.Injective (Triangular.slot (I := I) h) :=
        fun _ _ he => congrArg Prod.fst he
      have hp := (Fact.out (p := p.Prime)).pos
      have hw : ∀ x : I × Fin s, 0 < genWeight p x := fun _ => pow_pos hp _
      obtain ⟨op⟩ := slotOp_nonempty hι hw (pow_pos hp h.val) (fun _ => rfl)
        (fun j => hE (j, h)) (fun i j => hA i j h) rh
      exact Triangular.step A E hE h r' op
  obtain ⟨r'⟩ := build s le_rfl
  exact Triangular.finish A E r'

end OAI.NumberTheory.ABC.Polar
end
end

section
-- module Solutions.OAIQ845VU.ABC_Polar_Signs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sign matrices

Sign-matrix existence of `polar:signs`, §5 (not including the
observation about choosing Q). We use the binary BCH construction as
in that proof (which cites Alon–Babai–Itai). Only even moments are needed:
the columns are signs indexed by `x` in a finite field of characteristic
two, corresponding to characters with frequencies `(x, x^3)`. Products
of four such columns sum to zero by character orthogonality and the
Sidon property, whenever one index occurs only once. This suffices for
the second and fourth moment conditions: in `Signs.criterion` we verify
by induction adding one column at a time, observing that the mixed
terms with an odd number of factors from that column sum to zero.
-/

namespace OAI.NumberTheory.ABC.Polar
namespace Signs

open Fintype

section Criterion

variable {I J : Type*} [Fintype I]

/-- A sufficient condition: vanishing of fourth mixed moments with
an index occurring just once. -/
theorem criterion (a : I → J → ℝ) (ha : ∀ i j, a i j ^ 2 = 1)
    (hz : ∀ r j k l, r ≠ j → r ≠ k → r ≠ l →
      ∑ i, a i r * a i j * a i k * a i l = 0)
    (v : J → ℝ) (s : Finset J) :
    ∑ i, (∑ j ∈ s, a i j * v j) ^ 2 = card I * ∑ j ∈ s, v j ^ 2 ∧
    ∑ i, (∑ j ∈ s, a i j * v j) ^ 4 ≤ 3 * (card I : ℝ) * (∑ j ∈ s, v j ^ 2) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert r s hr ih =>
    let x i := ∑ j ∈ s, a i j * v j
    have nr {j} (hj : j ∈ s) : r ≠ j := fun h ↦ hr (h.symm ▸ hj)
    have step (b : I → ℝ) (hb : ∀ j ∈ s, ∑ i, b i * a i j = 0) :
        ∑ i, b i * x i = 0 := by
      simp only [x, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp_rw [← mul_assoc, ← Finset.sum_mul, hb j hj, zero_mul]
    have sum_zero : ∑ i, a i r * x i = 0 := by
      refine step _ (fun j hj ↦ ?_)
      rw [← hz r j j j (nr hj) (nr hj) (nr hj)]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      rw [mul_assoc (a i r * _), ← pow_two, ha, mul_one]
    have cube_zero : ∑ i, a i r * x i ^ 3 = 0 := by
      simp only [pow_succ, pow_zero, one_mul, ← mul_assoc]
      refine step _ (fun j hj ↦ ?_)
      simp_rw [mul_right_comm _ (x _) (a _ j)]
      refine step _ (fun k hk ↦ ?_)
      simp_rw [mul_right_comm _ (x _) (a _ k)]
      exact step _ (fun l hl ↦ hz r j k l (nr hj) (nr hk) (nr hl))
    simp only [Finset.sum_insert hr]
    obtain ⟨h2, h4⟩ := ih
    change (∑ i, x i ^ 2) = _ at h2
    change (∑ i, x i ^ 4) ≤ _ at h4
    change (∑ i, (a i r * v r + x i) ^ 2) = _ ∧
      (∑ i, (a i r * v r + x i) ^ 4) ≤ _
    constructor
    · have id (i : I) : (a i r * v r + x i) ^ 2 =
          v r ^ 2 + 2 * v r * (a i r * x i) + x i ^ 2 := by
        linear_combination (v r ^ 2) * ha i r
      simp only [id, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, sum_zero, h2]
      ring
    · have id (i : I) : (a i r * v r + x i) ^ 4 =
          v r ^ 4 +
          4 * v r ^ 3 * (a i r * x i) +
          6 * v r ^ 2 * x i ^ 2 +
          4 * v r * (a i r * x i ^ 3) +
          x i ^ 4 := by
        linear_combination ((a i r ^ 2 + 1) * v r ^ 4 + 4 * a i r * v r ^ 3 * x i +
          6 * v r ^ 2 * x i ^ 2) * ha i r
      simp only [id, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, sum_zero, cube_zero, h2]
      have hp : 0 ≤ 2 * (card I : ℝ) * v r ^ 4 := by positivity
      linear_combination h4 + hp

end Criterion

section BCH

variable {F : Type*} [Field F] [CharP F 2]

lemma sidon (a b c d : F) (hb : a ≠ b) (hc : a ≠ c) (hd : a ≠ d)
    (hs : a + b + c + d = 0) :
    a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 ≠ 0 := by
  have h : a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 = (a + b) * (a + c) * (a + d) := by
    rw [← CharTwo.add_eq_zero.mp hs]
    clear hb hc hd hs
    grind only
  rw [h]
  exact mul_ne_zero (mul_ne_zero (CharTwo.add_eq_zero.not.mpr hb)
    (CharTwo.add_eq_zero.not.mpr hc)) (CharTwo.add_eq_zero.not.mpr hd)

/-- Use the additive character attached to the absolute trace.
Compare Mathlib `AddChar.FiniteField.primitiveChar`; here we
target ℤ and use trace surjectivity. -/
lemma exists_char [Finite F] : ∃ χ : AddChar F ℤ, χ.IsPrimitive := by
  let : Algebra (ZMod 2) F := ZMod.algebra _ _
  let ψ := AddChar.zmodChar 2 (show (-1 : ℤ) ^ 2 = 1 by norm_num)
  let f := Algebra.trace (ZMod 2) F
  refine ⟨ψ.compAddMonoidHom f.toAddMonoidHom,
    AddChar.IsPrimitive.of_ne_one (AddChar.ne_one_iff.mpr ?_)⟩
  obtain ⟨x, hx⟩ := Algebra.trace_surjective (ZMod 2) F 1
  refine ⟨x, ?_⟩
  change ψ ((Algebra.trace (ZMod 2) F) x) ≠ 1
  rw [hx]
  rw [AddChar.zmodChar_apply]
  decide

lemma bch [Fintype F] {J : Type*} [Fintype J] (x : J ↪ F) :
    ∃ A : F × F → J → ℤ, (∀ i j, |A i j| = 1) ∧ Moments A := by
  classical
  obtain ⟨χ, hχ⟩ := exists_char (F := F)
  let A (i : F × F) (j : J) := χ (i.1 * x j + i.2 * x j ^ 3)
  have hsq (i : F × F) (j : J) : A i j ^ 2 = 1 := by
    rw [pow_two]
    unfold A
    rw [← AddChar.map_add_eq_mul, CharTwo.add_self_eq_zero, AddChar.map_zero_eq_one]
  refine ⟨A, fun i j ↦ ?_, ?_⟩
  · rcases sq_eq_one_iff.mp (hsq i j) with h | h <;> simp [h]
  have hcrit := criterion (fun i j ↦ (A i j : ℝ))
    (fun i j ↦ by exact_mod_cast hsq i j)
  suffices hz : ∀ r j k l, r ≠ j → r ≠ k → r ≠ l →
      ∑ i, (A i r : ℝ) * A i j * A i k * A i l = 0 from
    ⟨fun v ↦ (hcrit hz v Finset.univ).1, fun v ↦ (hcrit hz v Finset.univ).2⟩
  intro r j k l hj hk hl
  norm_cast
  let a := x r + x j + x k + x l
  let b := x r ^ 3 + x j ^ 3 + x k ^ 3 + x l ^ 3
  have hprod (i : F × F) : A i r * A i j * A i k * A i l = χ (i.1 * a) * χ (i.2 * b) := by
    simp only [A, ← AddChar.map_add_eq_mul]
    congr 1
    dsimp [a, b]
    ring
  simp_rw [hprod]
  rw [sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [AddChar.sum_mulShift a hχ, AddChar.sum_mulShift b hχ]
  by_cases ha : a = 0
  · have hb : b ≠ 0 := sidon _ _ _ _ (x.injective.ne hj)
      (x.injective.ne hk) (x.injective.ne hl) ha
    simp [hb]
  · simp [ha]

end BCH
end Signs

open Fintype

/-- Sign matrices with controlled second and fourth moments. -/
theorem signs : SignsStatement := by
  rintro Q hQ ⟨b, rfl⟩ J _ n hJ ⟨t, ht⟩
  let F := GaloisField 2 b
  let : Fintype F := Fintype.ofFinite _
  have hF : card F = 2 ^ b := card_eq_nat_card.trans
    (GaloisField.card 2 b (by rintro rfl; simp at hQ))
  obtain ⟨x⟩ : Nonempty (J ↪ F) :=
    Function.Embedding.nonempty_of_card_le (hJ.trans_eq hF.symm)
  obtain ⟨A, ha, hm⟩ := Signs.bch x
  let e : Fin n ≃ Fin t × F × F := Fintype.equivOfCardEq (by
    simp only [card_prod, Fintype.card_fin, ht, hF]
    ring)
  exact ⟨fun i ↦ A (e i).2, fun _ _ ↦ ha _ _, hm.replicate.reindex e⟩

end OAI.NumberTheory.ABC.Polar
end

section
-- module Solutions.OAIQ845VU.ABC_Polar
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Equivariant polarization

Entry point for §5.
-/

section

namespace OAI.NumberTheory.ABC.Polar

open OAI.NumberTheory.ABC.Witt Filter Fintype

/-- Equivariant polarization (§5), jet-compatible form. -/
theorem polar : PolarStatement := by
  intro I J _ _ _ _ A s q hA hs hq
  classical
  filter_upwards [lineRetraction hA hq, eventually_gt_atTop (card I * q)] with p hp hb
  intro hp'
  let : NeZero s := ⟨hs.ne'⟩
  obtain ⟨⟨b, hb'⟩, ⟨r⟩⟩ := hp
  let D := card I * q * p ^ (s - 1) / 10000
  have hpow : 0 < p ^ (s - 1) := pow_pos hp'.out.pos _
  have hdiv : D / p ^ (s - 1) ≤ card I * q / 10000 := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_div_mul_right _ _ hpow]
  obtain ⟨r'⟩ := triRetraction_theorem hb' (image_isWeightedHomogeneous A)
    (image_coeff p A) r hdiv
  have hD : (D : ℝ) < (p : ℝ) ^ s := by
    have h : D < p ^ s :=
      calc D ≤ card I * q * p ^ (s - 1) := Nat.div_le_self _ _
           _ < p * p ^ (s - 1) := Nat.mul_lt_mul_of_pos_right hb hpow
           _ = p ^ s := by rw [← pow_succ', Nat.sub_add_cancel hs]
    exact_mod_cast h
  have hdeg (f : WP J s (ZMod p))
      (h : Deg (wt p) ((card I : ℝ) * q * (p : ℝ) ^ (s - 1) / 10000) f) :
      Deg (wt p) D f := by
    intro m hm
    have := (le_div_iff₀ (by norm_num : (0 : ℝ) < 10000)).mp (h m hm)
    rw [weight_wt] at this ⊢
    rw [Nat.cast_le, Nat.le_div_iff_mul_le (by decide : 0 < 10000)]
    exact_mod_cast this
  exact ⟨{
    T := transfer r' hD
    one := transfer_one r' hD
    deg := transfer_axis r' hD
    jet := fun hf hg h => jet_transfer r' hD (hdeg _ hf) (hdeg _ hg) h
  }⟩

end OAI.NumberTheory.ABC.Polar
end
end

section
-- module Solutions.OAIQ845VU.ABC_Transport_BoxArithmetic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Box expansion: estimates for one step size

We only need the case of very long Witt vectors and very large
starting box scale. Then the step increment `d = L/(8s)` is small
compared to the scale `L`, but large compared to `s` and the log of
the number of moves. Here we record elementary scale inequalities
useful for the group geometry.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.BoxAux

open Real

theorem one_plus_exp_le {x : ℝ} (hx : 0 ≤ x) : 1 + exp x ≤ exp (1 + x) :=
  calc
    _ ≤ (1 + 1) * exp x := by linarith only [one_le_exp hx]
    _ ≤ _ := by rw [exp_add]; gcongr; exact add_one_le_exp 1

theorem ceil_exp_le {x : ℝ} (hx : 0 ≤ x) : (⌈exp x⌉₊ : ℝ) ≤ exp (1 + x) :=
  calc
    _ ≤ 1 + exp x := by rw [add_comm]; exact (Nat.ceil_lt_add_one (exp_pos x).le).le
    _ ≤ _ := one_plus_exp_le hx

theorem budget_length {s : ℕ} (hs : (1000 : ℝ) ≤ s) :
    ((s : ℝ) + 1) ^ 2 * 8 ^ s ≤ exp ((s : ℝ) ^ 2) := by
  calc
    _ ≤ (exp s) ^ 2 * (exp 7) ^ s := by
      gcongr
      · exact add_one_le_exp s
      · simpa only [show (7 : ℝ) + 1 = 8 from by norm_num] using add_one_le_exp 7
    _ ≤ _ := by
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
      gcongr
      push_cast
      nlinarith

theorem budget_card {s L : ℝ} (hs : 1000 ≤ s) (hL : 1 ≤ L) :
    (s + 1) ^ 2 * (1 + s * L) ≤ 4 * s ^ 3 * L := by
  obtain ⟨x, hx, rfl⟩ := exists_nonneg_add_of_le hs
  obtain ⟨y, hy, rfl⟩ := exists_nonneg_add_of_le hL
  rw [← sub_nonneg]
  ring_nf
  positivity

namespace Scales
variable {s : ℕ} {L d : ℝ}

theorem of_ge (hs : 1000 ≤ s) (hL : (s : ℝ) ^ 4 ≤ L) :
    Scales s L (L / (8 * s)) := by
  have h : (1000 : ℝ) ≤ s := by exact_mod_cast hs
  have hs' : (0 : ℝ) < s := by linarith only [h]
  refine ⟨h, by field_simp, ?_⟩
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = 800 * (s : ℝ) ^ 3 := by ring
    _ ≤ s * (s : ℝ) ^ 3 := by gcongr; linarith only [h]
    _ = (s : ℝ) ^ 4 := by ring
    _ ≤ L := hL

variable (h : Scales s L d)
include h

theorem d_ge' : 100 * (s : ℝ) ≤ d :=
  le_trans (by nlinarith only [h.s_ge]) h.d_ge

theorem d_nonneg : 0 ≤ d :=
  le_trans (by positivity) h.d_ge'

theorem large_gap : 8000 * d ≤ L := by
  rw [h.L_eq]
  exact mul_le_mul_of_nonneg_right (by linarith only [h.s_ge]) h.d_nonneg

theorem L_one : 1 ≤ L := by
  linarith only [h.large_gap, h.d_ge', h.s_ge]

theorem L_nonneg : 0 ≤ L := zero_le_one.trans h.L_one

theorem gap_size : 1 + (L + d) ≤ 2 * L := by
  linarith only [h.large_gap, h.d_ge', h.s_ge]

theorem conj_budget :
    (s : ℝ) + ((s : ℝ) + L / 4 + (-L + L / 4)) + L / 4 ≤ -d := by
  linarith only [h.large_gap, h.d_ge', h.s_ge]

theorem boundary_budget (w : ℝ) :
    (⌈exp (d / 2)⌉₊ : ℝ) * ((s : ℝ) + 1) ^ 2 * 2 *
      exp ((s : ℝ) - d + w) ≤ exp w := by
  calc
    _ ≤ exp (1 + d / 2) * exp s ^ 2 * exp 1 * exp ((s : ℝ) - d + w) := by
      gcongr
      · exact ceil_exp_le (by linarith only [h.d_nonneg])
      · exact add_one_le_exp s
      · linarith only [add_one_le_exp 1]
    _ ≤ _ := by
      rw [← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add]
      gcongr
      push_cast
      linarith only [h.d_ge', h.s_ge]

theorem prefix_budget {n : ℕ} (hn : (n : ℝ) ≤ exp ((s : ℝ) ^ 2)) :
    (1 + n * (((s : ℝ) + 1) * exp (1 + d))) ^ (s + 1) ≤ exp (L / 4) := by
  calc
    _ ≤ (1 + exp ((s : ℝ) ^ 2) * (exp s * exp (1 + d))) ^ (s + 1) := by
      gcongr
      exact add_one_le_exp s
    _ ≤ exp (1 + ((s : ℝ) ^ 2 + ((s : ℝ) + (1 + d)))) ^ (s + 1) := by
      rw [← exp_add, ← exp_add]
      gcongr
      have := h.d_nonneg
      apply one_plus_exp_le
      positivity
    _ ≤ _ := by
      rw [← exp_nat_mul]
      gcongr
      rw [h.L_eq]
      push_cast
      -- extra margin covers the log of the word length
      obtain ⟨y, hy, rfl⟩ := exists_nonneg_add_of_le h.d_ge
      obtain ⟨x, hx, he⟩ := exists_nonneg_add_of_le h.s_ge
      rw [← he, ← sub_nonneg]
      ring_nf
      positivity

end Scales
end OAI.NumberTheory.ABC.Transport.BoxAux
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Shared_Matrix_UnitriangularGrowth
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polynomial growth of unitriangular products

An entrywise norm bound, with no need for an order on all blocks.
-/

section

namespace Matrix

variable {R α ι : Type*} [SeminormedRing R] [NormOneClass R]
    [Preorder α] [Fintype ι] [DecidableEq ι]

theorem entry_norm_prod_le (l : List (Matrix ι ι R)) {B : ℝ} (hB : 0 ≤ B)
    {grade : ι → α} (ht : ∀ A ∈ l, BlockUnitriangular A grade)
    (h : ∀ A ∈ l, ∀ i j, ‖A i j‖ ≤ B) (i j : ι) :
    ‖l.prod i j‖ ≤ (1 + l.length * (Fintype.card ι * B)) ^ Fintype.card ι := by
  let D i := blockDepth (OrderDual.toDual ∘ grade) i
  let C := Fintype.card ι * B
  have hC : 0 ≤ C := by unfold C; positivity
  suffices ‖l.prod i j‖ ≤ (1 + l.length * C)^(D i+1) from
    this.trans (pow_le_pow_right₀ (by simp <;> positivity)
      (blockDepth_lt_card _ i))
  induction l generalizing i with
  | nil =>
    rw [List.prod_nil, one_apply]
    split <;> simp
  | cons A l ih =>
    specialize ih (fun a ha => ht _ (.tail _ ha)) (fun a ha => h _ (.tail _ ha))
    have hA := ht A (.head ..)
    let x := 1 + l.length * C
    have hx : 1 ≤ x := by simp [x] <;> positivity
    rw [List.prod_cons, show A * l.prod = l.prod + (A - 1) * l.prod by
      rw [Matrix.sub_mul, Matrix.one_mul, add_sub_cancel],
      Matrix.add_apply, List.length_cons, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    have hh : ‖((A - 1) * l.prod) i j‖ ≤ C * x^(D i) := by
      have hw (k : ι) : ‖(A - 1) i k * l.prod k j‖ ≤ B * x^(D i) := by
        by_cases he : (A - 1) i k = 0
        · rw [he, zero_mul, norm_zero]
          positivity
        have hlt := hA.sub_one.lt he
        have hd : D k < D i := blockDepth_lt hlt
        rw [Matrix.sub_apply, one_apply_ne (ne_of_apply_ne _ hlt.ne), sub_zero]
        exact (norm_mul_le ..).trans <|
          mul_le_mul (h A (.head ..) i k)
            ((ih k).trans (pow_le_pow_right₀ hx hd)) (norm_nonneg _) hB
      rw [Matrix.mul_apply]
      simpa [C, mul_assoc] using norm_sum_le_of_le Finset.univ (fun k _ => hw k)
    refine (norm_add_le ..).trans ((add_le_add (ih _) hh).trans ?_)
    rw [pow_succ', pow_succ', ← add_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right hC) _) (by positivity)

end Matrix
end
end

section
-- module Solutions.OAIQ845VU.ABC_Transport_BoxDilation
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Decoder.Root.elem_neg _root_.OAI.NumberTheory.ABC.Decoder.Root.elem_zero _root_.OAI.NumberTheory.ABC.Decoder.Root.map_elem _root_.OAI.NumberTheory.ABC.Decoder.central_neg _root_.OAI.NumberTheory.ABC.Decoder.central_zero _root_.OAI.NumberTheory.ABC.Decoder.entry_map _root_.OAI.NumberTheory.ABC.Decoder.entry_one _root_.OAI.NumberTheory.ABC.Decoder.map_central _root_.OAI.NumberTheory.ABC.Decoder.map_simple _root_.OAI.NumberTheory.ABC.Decoder.ofEntry_entry _root_.OAI.NumberTheory.ABC.Decoder.simple_neg _root_.OAI.NumberTheory.ABC.Decoder.simple_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Carnot dilation and growth

To estimate relative displacements in a mask box, we will apply the
group's dilation with parameter `exp (-L)`. Then ordinary matrix
product estimates suffice. We need one stronger estimate for products
of many matrices (up to the word length), supplied by
`entry_norm_prod_le`: unitriangular products have polynomial,
not exponential, growth in the number of factors and their norms.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.BoxAux

open Matrix (BlockUnitriangular entry_norm_prod_le)

open Decoder OAI.LinearAlgebra Real

variable {s : ℕ}

theorem dil_root (g : G s ℤ) (r : Root s) (L : ℝ) :
    dil L g r.i r.j = exp (-(r.step * L)) * ((Decoder.entry g r : ℤ) : ℝ) := by
  rw [← mul_neg, exp_nat_mul]
  rfl

private theorem dil_tri (g : G s ℤ) (L : ℝ) :
    BlockUnitriangular (dil L g) id := by
  intro i j h
  have h' : j ≤ i := le_of_not_gt h
  rcases h'.eq_or_lt with rfl | hlt
  · rw [Matrix.one_apply_eq]
    exact (dilUT L g).diag_one _
  · rw [Matrix.one_apply_ne hlt.ne']
    exact (dilUT L g).below_diag_zero hlt

variable {A B : RM s} {E F : ℝ}

theorem Bound.mono (h : Bound A E) (hef : E ≤ F) : Bound A F :=
  fun i j => (h i j).trans (exp_le_exp.mpr hef)

theorem Bound.mul (h : Bound A E) (h' : Bound B F) :
    Bound (A * B) (s + E + F) := by
  intro i j
  calc
    _ ≤ ∑ k, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin (s + 1), exp E * exp F :=
      Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (h _ _) (h' _ _) (abs_nonneg _) (exp_pos _).le
    _ ≤ exp _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
        Nat.cast_add, Nat.cast_one, add_assoc, exp_add, exp_add]
      exact mul_le_mul_of_nonneg_right (add_one_le_exp _) (by positivity)

variable {g : G s ℤ} {L : ℝ}

/-- To bound deviation from the identity, it suffices to bound the undilated entries
at roots. -/
theorem bound_dil_sub
    (h : ∀ r : Root s, |((Decoder.entry g r : ℤ) : ℝ)| ≤ exp (E + r.step * L)) :
    Bound (dil L g - 1) E := by
  intro i j
  rw [Matrix.sub_apply]
  by_cases hij : i < j
  · rw [Matrix.one_apply_ne hij.ne, sub_zero]
    let r : Root s := ⟨i, j, hij⟩
    change |dil L g r.i r.j| ≤ _
    rw [dil_root, abs_mul, abs_of_pos (exp_pos _)]
    refine (mul_le_mul_of_nonneg_left (h r) (exp_pos _).le).trans ?_
    rw [← exp_add, neg_add_eq_sub, add_sub_cancel_right]
  · rw [dil_tri g L hij, sub_self, abs_zero]
    exact (exp_pos _).le

theorem Bound.of_sub (h : Bound (dil L g - 1) E) (hE : 0 ≤ E) :
    Bound (dil L g) E := by
  intro i j
  rcases eq_or_ne i j with rfl | hij
  · have hd : dil L g i i = 1 := (dilUT L g).diag_one _
    rw [hd, abs_one]
    exact one_le_exp hE
  · simpa only [Matrix.sub_apply, Matrix.one_apply_ne hij, sub_zero] using h i j

theorem Bound.root_sub {g' : G s ℤ}
    (h : Bound (dil L g - dil L g') E) (r : Root s) :
    |((Decoder.entry g r - Decoder.entry g' r : ℤ) : ℝ)| ≤ exp (E + r.step * L) := by
  rw [Int.cast_sub]
  apply le_of_mul_le_mul_left _ (exp_pos (-(r.step * L)))
  rw [← exp_add, neg_add_eq_sub, add_sub_cancel_right]
  specialize h r.i r.j
  rwa [Matrix.sub_apply, dil_root, dil_root, ← mul_sub, abs_mul, abs_of_pos (exp_pos _)] at h

theorem bound_conj {d : ℝ} (sc : Scales s L d) {z : G s ℤ}
    (hz : Bound (dil L z - 1) (-L + L / 4))
    (hg : Bound (dil L g) (L / 4)) (hi : Bound (dil L g⁻¹) (L / 4)) :
    Bound (dil L (g * z * g⁻¹) - 1) (-d) := by
  have h := ((hg.mul hz).mul hi).mono sc.conj_budget
  rwa [mul_sub, mul_one, sub_mul, ← map_mul, ← map_mul, ← map_mul,
    mul_inv_cancel, map_one] at h

/-- Growth bound for the words we will use. A log bound `1+d` on each dilated
factor is acceptable, since the growth estimate of degree `s+1` multiplies
the cost roughly by `s`, and `sd=L/8`. -/
theorem bound_prod {d : ℝ} (sc : Scales s L d)
    (l : List (G s ℤ))
    (hlen : (l.length : ℝ) ≤ exp ((s : ℝ) ^ 2))
    (hh : ∀ x ∈ l, Bound (dil L x) (1 + d)) :
    Bound (dil L l.prod) (L / 4) := by
  let l' := l.map (dil L)
  have tri : ∀ A ∈ l', BlockUnitriangular A id := by
    intro A hA
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hA
    exact dil_tri x L
  have small : ∀ A ∈ l', ∀ i j, ‖A i j‖ ≤ exp (1 + d) := by
    intro A hA
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hA
    exact hh x hx
  rw [map_list_prod]
  intro i j
  refine (entry_norm_prod_le l' (exp_pos _).le tri small i j).trans ?_
  rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  apply sc.prefix_budget
  simpa only [l', List.length_map] using hlen

open scoped Pointwise

/-- Power-set version of the growth estimate. -/
theorem bound_pow {d : ℝ} (sc : Scales s L d)
    {S : Set (G s ℤ)} (hh : ∀ x ∈ S, Bound (dil L x) (1 + d))
    {n : ℕ} (hn : (n : ℝ) ≤ exp ((s : ℝ) ^ 2))
    (hg : g ∈ S ^ n) : Bound (dil L g) (L / 4) := by
  obtain ⟨f, rfl⟩ := Set.mem_pow.mp hg
  apply bound_prod sc _ (by simpa using hn)
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact hh _ (f i).property

end OAI.NumberTheory.ABC.Transport.BoxAux
end
end
end

section
-- module Solutions.OAIQ845VU.ABC_Transport_Match
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Matching empirical distributions by a permutation

§7. Loss here is the fraction unmatched. In transport this directly
bounds the leakage of transporting along the permutation.
-/

section

namespace OAI.NumberTheory.ABC.Transport

variable {ι α β : Type} [Fintype ι]

namespace Match

open Function

variable {x y : ι → α} {a : ℝ}

theorem map (h : Match x y a) (f : α → β) :
    Match (fun i => f (x i)) (fun i => f (y i)) a := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, le_trans (Nat.cast_le.mpr ?_) he⟩
  exact Nat.card_le_card_of_injective _
    (Subtype.impEmbedding _ _ (fun _ => mt (congrArg f))).injective

/-- A partial matching on the good set suffices when `x` is injective. -/
theorem of_partial (hx : Injective x) (bad : ι → Prop)
    (hbad : (Nat.card {i // bad i} : ℝ) ≤ a * Fintype.card ι)
    (h : ∀ i, ¬ bad i → ∃ j, y j = x i) : Match x y a := by
  choose f hf using fun i : {i // ¬ bad i} => h i.val i.property
  have inj : Injective f := by
    intro i j he
    apply Subtype.ext
    apply hx
    rw [← hf i, ← hf j, he]
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair _ _ Subtype.val_injective inj
  refine ⟨e, le_trans (Nat.cast_le.mpr ?_) hbad⟩
  refine Nat.card_le_card_of_injective _ (Subtype.impEmbedding _ _ ?_).injective
  intro i hne
  by_contra hb
  let j : {i // ¬ bad i} := ⟨i, hb⟩
  apply hne
  change x j.val = y (e j.val)
  rw [he, hf]

end Match

end OAI.NumberTheory.ABC.Transport
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_AGL_Tile
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tiles for affine unitriangular actions

In `AGL ι (ZMod V)`, given a block order on `ι` and widths `w i ∣ V`, tile by
the integral upper affine box of widths `w i` (in row `i`). Namely we give
an integral affine coordinate `tile` in the box, which intertwines left
multiplication whenever the product remains in the box.

Construction: within each coset, factor a modular upper affine element as
`P = tile * Z⁻¹`, `Z` upper affine with slots in row `i` divisible by `w i`.
The factorization is unique by triangularity (solve `P*Z=tile` one column
at a time, bottom-up). Existence follows by counting.

* `OAI.NumberTheory.Transcendence.AGL.Tiling.tile_mul`: local equivariance in the tile.
* `.step`: equivariance on interior and preservation of (shallower) interior.
* `.rare_not_interior`: most points are interior if the margins are small
  relative to the widths.
* `.turnkey`, `.exists_adequate`: widths and margins giving both the rarity
  and the equivariance for given walk parameters.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Matrix

open Function

/-! ## Counting boundary slots -/

namespace Rare

variable {X Y : Type*} {A B : ℕ} {p q : X → Prop}

theorem mono [Finite X] (h : Rare A p) (hq : ∀ x, q x → p x) : Rare A q :=
  (Nat.mul_le_mul_left _ (Nat.card_mono (s := q) (t := p) (Set.toFinite _) (fun _ => hq _))).trans h

protected theorem equiv (h : Rare A p) (e : Y ≃ X) : Rare A (fun y => p (e y)) := by
  let e' : {y // p (e y)} ≃ Subtype p := e.subtypeEquiv fun _ => Iff.rfl
  unfold Rare
  rw [Nat.card_congr e', Nat.card_congr e]
  exact h

theorem fst (h : Rare A p) (Y : Type*) : Rare A (fun z : X × Y => p z.1) := by
  let e : {z : X × Y // p z.1} ≃ Subtype p × Y :=
    ⟨fun z => (⟨z.1.1, z.2⟩, z.1.2), fun z => ⟨(z.1.1, z.2), z.1.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Rare, Nat.card_congr e, Nat.card_prod, Nat.card_prod, ← mul_assoc]
  exact Nat.mul_le_mul_right _ h

theorem eval {Z : Y → Type*} {y : Y} {r : Z y → Prop} (h : Rare A r) :
    Rare A (fun f : (y' : Y) → Z y' => r (f y)) := by
  classical
  exact (h.fst _).equiv (Equiv.piSplitAt y Z)

protected theorem «exists» [Finite X] [Fintype Y] {r : Y → X → Prop}
    (h : ∀ y, Rare (A * Fintype.card Y) (r y)) :
    Rare A (fun x => ∃ y, r y x) := by
  let f : (Σ y, Subtype (r y)) → {x // ∃ y, r y x} := fun z => ⟨z.2.1, z.1, z.2.2⟩
  have hf : Surjective f := by rintro ⟨x, y, hy⟩; exact ⟨⟨y, x, hy⟩, rfl⟩
  refine (Nat.mul_le_mul_left A (Nat.card_le_card_of_surjective f hf)).trans ?_
  rw [Nat.card_sigma]
  cases isEmpty_or_nonempty Y
  · simp
  rw [← mul_le_mul_iff_right₀ (Fintype.card_pos (α := Y)), ← mul_assoc, mul_comm _ A,
    Finset.mul_sum]
  exact Finset.sum_le_card_nsmul _ _ _ (fun y _ => h y)

protected theorem or [Finite X] (hp : Rare (A * 2) p) (hq : Rare (A * 2) q) :
    Rare A (fun x => p x ∨ q x) := by
  simpa using Rare.exists (A := A) (r := fun b : Bool => if b then q else p) (by
    rintro (_ | _) <;> simpa)

theorem fin_lt {n t : ℕ} (h : A * t ≤ n) : Rare A (fun x : Fin n => x.val < t) := by
  let f : {x : Fin n // x.val < t} → Fin t := fun x => ⟨x.1.1, x.2⟩
  have hf : Injective f := fun _ _ e => Subtype.ext (Fin.ext (congrArg (@Fin.val t) e))
  refine (Nat.mul_le_mul_left A (Nat.card_le_card_of_injective f hf)).trans ?_
  simpa

theorem fin_boundary {n t : ℕ} (h : A * 2 * t ≤ n) :
    Rare A (fun x : Fin n => x.val < t ∨ n ≤ x.val + t) :=
  (fin_lt h).or (((fin_lt h).equiv Fin.revPerm).mono fun x hx => by
    change n ≤ x.val + t at hx
    change n - (x.val + 1) < t
    omega)

end Rare

/-! ## Bounds including the inverse -/

open Matrix

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ845VU.ABC_Transport_BoxBoundary
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Mask boxes: cardinality and boundary estimates

For the uniform measure on an integral box, an injection that rarely
leaves the box can be realized except on the rare set by a permutation.
If the displacement in each coordinate is small compared to the side
length, the boundary estimate is immediate by taking a union bound over
coordinates.

`match_left`, `match_right`: left and right multiplication by a fixed
element whose dilation is close to the identity. The only estimate on
the displacement we need is the matrix bound in `Dilation`.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Transport.Box

open Real Decoder BoxAux

variable {s : ℕ} {L d B : ℝ}

theorem root_card_aux (s : ℕ) :
    Fintype.card (Root s) ≤ (s + 1) ^ 2 :=
  (Root.card_le s).trans (by gcongr; omega)

/-- Width of the discrete cube along root `r`, on the corresponding
log scale. -/
private theorem width_le (hB : 0 ≤ B) (r : Root s) :
    (boxWidth B r : ℝ) ≤ exp (1 + s * B) :=
  (ceil_exp_le (mul_nonneg (Nat.cast_nonneg _) hB)).trans (by
    gcongr
    exact r.step_le)

theorem card_bound (sc : Scales s L d) :
    Real.log (Fintype.card (Box s L)) ≤ 4 * (s : ℝ) ^ 3 * L := by
  have hc : 0 < (Fintype.card (Box s L) : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (Real.log_le_iff_le_exp hc).mpr
  rw [Fintype.card_congr equivCoord, Fintype.card_pi, Nat.cast_prod]
  simp only [Fintype.card_fin]
  have hL := sc.L_nonneg
  calc
    _ ≤ ∏ _r : Root s, exp (1 + s * L) :=
      Finset.prod_le_prod (by intros; positivity) (fun r _ => width_le hL r)
    _ ≤ _ := by
      rw [Finset.prod_const, Finset.card_univ, ← exp_nat_mul, exp_le_exp]
      exact le_trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast root_card_aux s) (by positivity))
        (budget_card sc.s_ge sc.L_one)

theorem entry_val (g : Box s B) (r : Root s) :
    Decoder.entry g.val r = (g.coord r).val := by
  rw [val, entry_ofEntry]

private theorem val_injective : Function.Injective (val : Box s B → _) := by
  intro x y h
  apply equivCoord.injective
  change x.coord = y.coord
  funext r
  apply Fin.ext
  have he := congrArg (fun g : G s ℤ => Decoder.entry g r) h
  simpa [entry_val] using he

theorem coord_lt (g : Box s B) (r : Root s) :
    ((g.coord r).val : ℝ) < exp (r.step * B) :=
  Nat.lt_ceil.mp (g.coord r).isLt

private theorem val_exists (g : G s ℤ)
    (h : ∀ r, 0 ≤ Decoder.entry g r ∧ Decoder.entry g r < boxWidth B r) :
    ∃ x : Box s B, x.val = g := by
  let x : Box s B := ⟨fun r => ⟨(Decoder.entry g r).toNat, by have := h r; omega⟩⟩
  refine ⟨x, entry_ext ?_⟩
  intro r
  rw [entry_val]
  exact Int.toNat_of_nonneg (h r).1

/-- Upon normalizing the box scale or larger, the deviation from identity
is small by at least the scale difference. -/
theorem bound_box_sub (x : Box s L) (h : L ≤ B) :
    Bound (dil B x.val - 1) (L - B) := by
  apply bound_dil_sub
  intro r
  rw [entry_val, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  apply (coord_lt x r).le.trans
  have hr : (1 : ℝ) ≤ r.step := by exact_mod_cast r.step_pos
  apply exp_le_exp.mpr
  nlinarith only [hr, h]

private theorem bound_box (x : Box s B) :
    Bound (dil B x.val) 0 := by
  have h := bound_box_sub x le_rfl
  rw [sub_self] at h
  exact h.of_sub le_rfl

open OAI.NumberTheory.Transcendence in
private theorem rare_boundary (sc : Scales s L d) :
    Rare ⌈exp (d / 2)⌉₊ (fun x : Box s B => boundary d x) := by
  let A := ⌈exp (d / 2)⌉₊
  have h (r : Root s) :
      A * Fintype.card (Root s) * 2 * margin B d r ≤ boxWidth B r := by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ ≤ A * ((s : ℝ) + 1) ^ 2 * 2 * exp (s - d + r.step * B) := by
        gcongr
        · exact_mod_cast root_card_aux s
        · exact Nat.floor_le (exp_pos _).le
      _ ≤ _ := le_trans (sc.boundary_budget _) (Nat.le_ceil _)
  have hall : Rare A (fun f : (r : Root s) → Fin (boxWidth B r) =>
      ∃ r, (f r).val < margin B d r ∨ boxWidth B r ≤ (f r).val + margin B d r) :=
    Rare.exists fun r => Rare.eval (Z := fun r => Fin (boxWidth B r)) (y := r)
      (Rare.fin_boundary (h r))
  exact hall.equiv equivCoord

private theorem boundary_card (sc : Scales s L d) :
    (Nat.card {x : Box s B // boundary d x} : ℝ) ≤
      exp (-(d / 2)) * Fintype.card (Box s B) := by
  apply le_of_mul_le_mul_left _ (exp_pos (d / 2))
  rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul,
    ← Nat.card_eq_fintype_card]
  exact le_trans
    (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
    (by rw [← Nat.cast_mul, Nat.cast_le]; exact rare_boundary sc)

/-- Any injective perturbation whose displacement is small after dilation
admits a match. -/
private theorem match_of_displacement (sc : Scales s L d)
    {f : Box s B → G s ℤ}
    (hi : Function.Injective f)
    (hf : ∀ x, Bound (dil B (f x) - dil B x.val) (s - d)) :
    Match f val (exp (-(d / 2))) := by
  apply Match.of_partial hi _ (boundary_card sc)
  intro x hx
  apply val_exists
  intro r
  have near : (Decoder.entry (f x) r - Decoder.entry x.val r).natAbs ≤ margin B d r := by
    apply Nat.le_floor
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact (hf x).root_sub r
  rw [entry_val] at near
  unfold boundary at hx
  push Not at hx
  specialize hx r
  omega

theorem match_left (sc : Scales s L d) {z : G s ℤ}
    (hz : Bound (dil B z - 1) (-d)) :
    Match (fun x : Box s B => z * x.val) val (exp (-(d / 2))) := by
  apply match_of_displacement sc
  · exact (mul_right_injective z).comp val_injective
  intro x
  rw [map_mul, ← sub_one_mul, sub_eq_add_neg (s : ℝ)]
  simpa only [add_zero] using hz.mul (bound_box x)

theorem match_right (sc : Scales s L d) {z : G s ℤ}
    (hz : Bound (dil B z - 1) (-d)) :
    Match (fun x : Box s B => x.val * z) val (exp (-(d / 2))) := by
  apply match_of_displacement sc
  · exact (mul_left_injective z).comp val_injective
  intro x
  rw [map_mul, ← mul_sub_one, sub_eq_add_neg (s : ℝ)]
  simpa only [add_zero] using (bound_box x).mul hz

end OAI.NumberTheory.ABC.Transport.Box
end
end
end

section
-- module Solutions.OAIQ845VU.ABC_Transport_BoxWord
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Efficient words for larger masks

Construct each mask as a product of short elementary moves. There
are two components:

* A unitriangular element is a product of one transvection per root,
  with parameter the corresponding entry, by taking rows in
  descending order.
* A transvection at a root of height `w` with parameter in
  `[0, M^w]` can be written as a word of length `8^w` (we allow
  padding) in simple-root transvections with parameter in
  `[-M, M]`. Here we recurse directly using the base-`M` quotient
  and remainder. Write the parameter as `q*M + 1*r`, and realize the
  two products as two commutators. We do not optimize the word length.

We use powers of sets for word length control.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.BoxAux

open scoped Pointwise
open Decoder OAI.LinearAlgebra

variable {s : ℕ}

section
variable {R : Type*} [CommRing R]

theorem elem_commutator (r : Root s) (k : r.Mid) (x y : R) :
    (r.left k).elem x * (r.right k).elem y *
      ((r.left k).elem x)⁻¹ * ((r.right k).elem y)⁻¹ =
    r.elem (x * y) := by
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  apply Unitriangular.toMatrix_injective
  simp only [Unitriangular.toMatrix_mul, Root.mat_elem, Matrix.transvection,
    Root.left_i, Root.left_j,
    Root.right_i, Root.right_j, mul_add, mul_one, add_mul, one_mul,
    Matrix.single_mul_single_same, ne_eq, k.property.2.ne', not_false_eq_true,
    Matrix.single_mul_single_of_ne, add_zero, r.lt.ne']
  ac_rfl

theorem mem_pow_card_root (S : Set (G s R)) (g : G s R)
    (h : ∀ r : Root s, r.elem (Decoder.entry g r) ∈ S) :
    g ∈ S ^ Fintype.card (Root s) := by
  -- Induct over the entries to include, prepending an entry on a maximal row.
  let part (t : Finset (Root s)) : G s R :=
    G.ofEntry fun r => if r ∈ t then Decoder.entry g r else 0
  suffices hall : ∀ t, part t ∈ S ^ t.card by
    simpa [part] using hall Finset.univ
  intro t
  induction t using Finset.induction_on_max_value Root.i with
  | empty =>
    simp only [Finset.card_empty, pow_zero, Set.mem_one]
    apply entry_ext
    intro r
    simp [part]
  | insert r t hr hmax ih =>
    rw [Finset.card_insert_of_notMem hr, pow_succ']
    refine ⟨_, h r, _, ih, entry_ext ?_⟩
    intro q
    rw [entry_mul, Finset.sum_eq_zero, add_zero]
    · by_cases he : r = q
      · subst q; simp [part, Root.entry_elem, hr]
      · simp [part, Root.entry_elem, he, Ne.symm he]
    · intro k _
      rw [Root.entry_elem]
      split
      · subst r
        have hn : q.right k ∉ t := fun ht => k.property.1.not_ge (hmax _ ht)
        simp [part, hn]
      · exact zero_mul _
end

private theorem simple_of_step_one (r : Root s) (h : r.step = 1) :
    ∃ i, r = Root.simple i := by
  unfold Root.step at h
  refine ⟨⟨r.i.val, by omega⟩, Root.ext (Fin.ext rfl) (Fin.ext ?_)⟩
  change _ = r.i.val + 1
  omega

private theorem split_right (r : Root s) (h : 1 < r.step) :
    ∃ k : r.Mid, (r.right k).step = 1 := by
  unfold Root.step at h
  refine ⟨⟨⟨r.j.val - 1, by omega⟩, ?_, ?_⟩, ?_⟩
  · change r.i.val < r.j.val - 1
    omega
  · change r.j.val - 1 < r.j.val
    omega
  · change r.j.val - (r.j.val - 1) = 1
    omega

theorem one_letters (s M : ℕ) [NeZero s] : 1 ∈ letters s M :=
  ⟨0, 0, Nat.zero_le _, (simple_zero _).symm⟩

theorem inv_letters_pow {M n : ℕ} {z : G s ℤ} (h : z ∈ letters s M ^ n) :
    z⁻¹ ∈ letters s M ^ n := by
  have hs : (letters s M)⁻¹ ⊆ letters s M := by
    rintro x ⟨i, t, ht, hz⟩
    exact ⟨i, -t, by simpa using ht, by rw [simple_neg, ← hz, inv_inv]⟩
  refine Set.pow_subset_pow_left hs ?_
  simpa only [inv_pow, Set.inv_mem_inv] using h

/-- Using two factors at cost `m` each produces their commutator at cost `4*m`. -/
private theorem comm_cost (r : Root s) (k : r.Mid) {M m : ℕ} {x y : ℤ}
    (hx : (r.left k).elem x ∈ letters s M ^ m)
    (hy : (r.right k).elem y ∈ letters s M ^ m) :
    r.elem (x * y) ∈ letters s M ^ (4 * m) := by
  rw [← elem_commutator r k, show 4 * m = m + m + m + m by omega,
    pow_add, pow_add, pow_add]
  exact Set.mul_mem_mul
    (Set.mul_mem_mul (Set.mul_mem_mul hx hy) (inv_letters_pow hx)) (inv_letters_pow hy)

theorem elem_cost [NeZero s] {M : ℕ} (hM : 0 < M)
    (w : ℕ) (r : Root s) (hw : r.step ≤ w) (n : ℕ) (hn : n ≤ M ^ r.step) :
    r.elem (n : ℤ) ∈ letters s M ^ (8 ^ w : ℕ) := by
  induction w generalizing r n with
  | zero => have := r.step_pos; omega
  | succ w ih =>
    rcases (Nat.succ_le_of_lt r.step_pos).eq_or_lt with he | he
    · obtain ⟨i, rfl⟩ := simple_of_step_one r he.symm
      apply Set.subset_pow (one_letters ..) (pow_ne_zero _ (by decide))
      exact ⟨i, n, by simpa using hn, rfl⟩
    -- Split off the last column step and make two products via commutators.
    obtain ⟨k, hright⟩ := split_right r he
    have hpair (x y : ℕ) (hx : x ≤ M ^ (r.left k).step) (hy : y ≤ M) :
        r.elem ((x * y : ℕ) : ℤ) ∈ letters s M ^ (4 * 8 ^ w : ℕ) := by
      rw [Nat.cast_mul]
      exact comm_cost r k
        (ih _ (by have := r.step_left_lt k; omega) _ hx)
        (ih _ (by omega) _ (by simpa only [hright, pow_one] using hy))
    have hq : n / M ≤ M ^ (r.left k).step := Nat.div_le_of_le_mul (by
      rw [← pow_succ', ← hright, r.step_add]
      exact hn)
    rw [show n = n / M * M + 1 * (n % M) by rw [one_mul, Nat.div_add_mod'],
      Nat.cast_add, Root.elem_add,
      show (8 : ℕ) ^ (w + 1) = 4 * 8 ^ w + 4 * 8 ^ w by rw [pow_succ]; omega,
      pow_add]
    exact Set.mul_mem_mul (hpair _ _ hq le_rfl)
      (hpair 1 _ (Nat.one_le_pow _ _ hM) (Nat.mod_lt _ hM).le)

/-- Extract prefix masks once membership in a power has been shown.
Allowing trailing identities makes later inductions easier. -/
theorem prefixes {α : Type*} [Monoid α] (S : Set α) (hone : 1 ∈ S)
    {x : α} {n : ℕ} (h : x ∈ S ^ n) :
    ∃ F : ℕ → α, F 0 = 1 ∧ F n = x ∧
      (∀ k, F k ∈ S ^ n) ∧ ∀ k, ∃ z ∈ S, F (k + 1) = F k * z := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero, Set.mem_one] at h
    refine ⟨fun _ => 1, rfl, h.symm, fun _ => Set.one_mem_pow hone, fun _ => ?_⟩
    exact ⟨1, hone, (one_mul _).symm⟩
  | succ n ih =>
    rw [pow_succ'] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    obtain ⟨F, h0, hn, he, hs⟩ := ih hb
    let F' : ℕ → α
      | 0 => 1
      | k + 1 => a * F k
    refine ⟨F', rfl, congrArg (a * ·) hn, ?_, ?_⟩
    · rintro (_ | k)
      · exact Set.one_mem_pow hone
      rw [pow_succ']
      exact Set.mul_mem_mul ha (he k)
    · rintro (_ | k)
      · exact ⟨a, ha, by simp [F', h0]⟩
      obtain ⟨z, hz, hF⟩ := hs k
      exact ⟨z, hz, by simp [F', hF, mul_assoc]⟩

end OAI.NumberTheory.ABC.Transport.BoxAux
end
end
end

section
-- module Solutions.OAIQ845VU.ABC_Transport_BoxMain
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Mask box geometry: conclusion

For a word provided by `Word`, we have control on all its prefixes,
by `Dilation`. Therefore small offset moves are still small after
conjugation by any prefix and admit matching permutations (`Boundary`).
This gives the geometry needed for one step of box expansion in §7.
-/

noncomputable section
namespace OAI.NumberTheory.ABC.Transport

open scoped Pointwise
open Real Decoder BoxAux

variable {s : ℕ} {L d : ℝ}

private theorem length_bound (hs : (1000 : ℝ) ≤ s) :
    (wordLength s : ℝ) ≤ exp ((s : ℝ) ^ 2) := by
  simpa [wordLength] using budget_length hs

private theorem mask_cost [NeZero s] (u : Box s L) :
    u.val ∈ letters s ⌈exp L⌉₊ ^ wordLength s := by
  have hm : 0 < ⌈exp L⌉₊ := Nat.ceil_pos.mpr (exp_pos _)
  unfold wordLength
  rw [mul_comm, pow_mul]
  apply Set.pow_subset_pow_right (Set.one_mem_pow (one_letters ..)) (Box.root_card_aux s)
  apply mem_pow_card_root
  intro r
  rw [Box.entry_val]
  apply elem_cost hm s r r.step_le
  rw [← Nat.cast_le (α := ℝ), Nat.cast_pow]
  apply (u.coord_lt r).le.trans
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le (Nat.le_ceil _) _

private theorem bound_elem (hL : 0 ≤ L) {t : ℤ} {E : ℝ}
    (h : |(t : ℝ)| ≤ exp (E + L)) (r : Root s) :
    Bound (dil L (r.elem t) - 1) E := by
  apply bound_dil_sub
  intro q
  rw [Root.entry_elem]
  split
  · apply h.trans
    have : (1 : ℝ) ≤ q.step := by exact_mod_cast q.step_pos
    gcongr
    exact le_mul_of_one_le_left hL this
  · simp only [Int.cast_zero, abs_zero]
    positivity

private theorem size_letter (sc : Scales s L d) {t : ℤ}
    (h : t.natAbs ≤ ⌈exp (L + d)⌉₊) :
    |(t : ℝ)| ≤ exp (1 + (L + d)) :=
  le_trans (by rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact Nat.cast_le.mpr h)
    (ceil_exp_le (add_nonneg sc.L_nonneg sc.d_nonneg))

private theorem bound_prefix (sc : Scales s L d) {g : G s ℤ}
    (h : g ∈ letters s ⌈exp (L + d)⌉₊ ^ wordLength s) :
    Bound (dil L g) (L / 4) := by
  apply bound_pow sc _ (length_bound sc.s_ge) h
  rintro _ ⟨i, t, ht, rfl⟩
  apply Bound.of_sub _ (add_nonneg zero_le_one sc.d_nonneg)
  apply bound_elem sc.L_nonneg
  rw [add_assoc, add_comm d]
  exact size_letter sc ht

private theorem node_match (sc : Scales s L d) {g : G s ℤ}
    (h : g ∈ letters s ⌈exp (L + d)⌉₊ ^ wordLength s)
    (i : Fin s) (j : ℤ) (hj : |(j : ℝ)| ≤ exp (L / 4)) :
    Match (fun x : Box s L => x.val * g) (fun x => x.val * g * simple i j)
      (exp (-(d / 2))) := by
  -- The offset move pulls back to right multiplication by a small element.
  have hb : Bound (dil L (g * simple i j * g⁻¹) - 1) (-d) := by
    apply bound_conj sc _ (bound_prefix sc h)
      (bound_prefix sc (inv_letters_pow h))
    apply bound_elem sc.L_nonneg
    rwa [show -L + L / 4 + L = L / 4 by ring]
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using
    ((Box.match_right sc hb).symm.map (· * g))

private theorem leak_eq : -L / (16 * s) = -(L / (8 * s) / 2) := by
  ring

private theorem step_eq :
    (1 + 1 / (8 * (s : ℝ))) * L = L + L / (8 * s) := by ring

/-- Quantitative mask-box geometry (§7). -/
theorem boxTheorems : BoxTheorems where
  wordLength_le hs := length_bound (by exact_mod_cast hs)
  log_card hs hL := Box.card_bound (Scales.of_ge hs hL)
  match_central hs hL y hy := by
    rw [leak_eq]
    have sc := Scales.of_ge hs hL
    apply Match.symm
    apply Box.match_left sc
    apply bound_elem sc.L_nonneg
    exact hy.trans (exp_le_exp.mpr (by linarith only [sc.large_gap, sc.d_nonneg]))
  match_mul {s L L'} hs hL hL' g := by
    rw [leak_eq]
    have sc := Scales.of_ge hs hL
    apply Box.match_left sc
    rw [hL', step_eq]
    simpa only [sub_add_eq_sub_sub, sub_self, zero_sub] using
      g.bound_box_sub (le_add_of_nonneg_right sc.d_nonneg)
  exists_word {s L L'} hs hL hL' u := by
    have : NeZero s := ⟨by omega⟩
    have sc := Scales.of_ge hs hL
    rw [step_eq] at hL'
    subst L'
    obtain ⟨F, h0, hend, hmem, hstep⟩ :=
      prefixes _ (one_letters ..) (mask_cost u)
    refine ⟨F, h0, hend, ?_, ?_⟩
    · intro k
      obtain ⟨_, ⟨i, t, ht, rfl⟩, he⟩ := hstep k
      exact ⟨i, t, (size_letter sc ht).trans (exp_le_exp.mpr sc.gap_size), he⟩
    · intro k i j hj
      rw [leak_eq]
      exact node_match sc (hmem k) i j hj

end OAI.NumberTheory.ABC.Transport
end
end

section
-- module Solutions.OAIQ845VU.ABC_Transport_EvenFibers
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Maps with equal-sized fibers

Utilities for repeating finite lists and changing their indexing. In particular, two
maps from one finite set to another, both having equal-sized fibers, agree after a
permutation.
-/

section

namespace OAI.NumberTheory.ABC.Transport

open Fintype

namespace EvenFibers

variable {ι κ τ : Type}

/-- A domain identified with a product, compatibility on the first coordinate. -/
theorem of_prod {f : κ → ι} (e : κ ≃ ι × τ) (hef : ∀ j, (e j).1 = f j) :
    EvenFibers f := by
  have h (i : ι) : Nat.card {j // f j = i} = Nat.card τ := by
    let e' : {j // f j = i} ≃ {x : ι × τ // x.1 = i} :=
      e.subtypeEquiv (by intro j; simp only [hef])
    exact Nat.card_congr <| e'.trans <|
      (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun a => a = i)).trans <|
        Equiv.uniqueProd _ _
  exact fun a b => (h a).trans (h b).symm

theorem equiv (e : κ ≃ ι) : EvenFibers (e : κ → ι) :=
  of_prod (e.trans (Equiv.prodUnique ι Unit).symm) fun _ => rfl

theorem id : EvenFibers (id : ι → ι) := equiv (Equiv.refl _)

theorem fst : EvenFibers (Prod.fst : ι × κ → ι) :=
  of_prod (Equiv.refl _) fun _ => rfl

theorem snd : EvenFibers (Prod.snd : ι × κ → κ) :=
  of_prod (Equiv.prodComm _ _) fun _ => rfl

variable [Fintype ι] [Fintype κ] {f : κ → ι}

theorem card_mul (hf : EvenFibers f) (i : ι) :
    card ι * Nat.card {j // f j = i} = card κ := by
  classical
  rw [← card_congr (Equiv.sigmaFiberEquiv f), card_sigma]
  have h (a : ι) : card {j // f j = a} = Nat.card {j // f j = i} := by
    rw [← Nat.card_eq_fintype_card]
    exact hf a i
  simp only [h, Finset.sum_const, Finset.card_univ, smul_eq_mul]

theorem card_fiber (hf : EvenFibers f) (i : ι) :
    Nat.card {j // f j = i} = card κ / card ι := by
  have : Nonempty ι := ⟨i⟩
  exact Nat.eq_div_of_mul_eq_right card_ne_zero (hf.card_mul i)

/-- Assign coordinates in each fiber. -/
theorem exists_prod (hf : EvenFibers f) :
    ∃ e : κ ≃ ι × Fin (card κ / card ι), ∀ j, (e j).1 = f j := by
  classical
  let e (i : ι) : {j // f j = i} ≃ Fin (card κ / card ι) :=
    equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, hf.card_fiber])
  exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans (.sigmaEquivProdOfEquiv e), fun _ => rfl⟩

theorem dvd (hf : EvenFibers f) : card ι ∣ card κ := by
  obtain ⟨e, -⟩ := hf.exists_prod
  rw [card_congr e, card_prod]
  exact dvd_mul_right _ _

theorem exists_of_dvd (h : card ι ∣ card κ) :
    ∃ f : κ → ι, EvenFibers f := by
  obtain ⟨d, hd⟩ := h
  let e : κ ≃ ι × Fin d := equivOfCardEq (by simpa only [card_prod, card_fin] using hd)
  exact ⟨fun j => (e j).1, of_prod e fun _ => rfl⟩

theorem comp [Fintype τ] {g : τ → κ} (hf : EvenFibers f) (hg : EvenFibers g) :
    EvenFibers (f ∘ g) := by
  obtain ⟨e, he⟩ := hf.exists_prod
  obtain ⟨d, hd⟩ := hg.exists_prod
  apply of_prod (d.trans ((e.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)))
  intro t
  change (e (d t).1).1 = f (g t)
  rw [he, hd]

/-- Align two maps by permuting the domain. -/
theorem exists_perm {g : κ → ι} (hf : EvenFibers f) (hg : EvenFibers g) :
    ∃ e : Equiv.Perm κ, ∀ j, f j = g (e j) := by
  obtain ⟨e, he⟩ := hf.exists_prod
  obtain ⟨d, hd⟩ := hg.exists_prod
  refine ⟨e.trans d.symm, fun j => ?_⟩
  rw [← he, ← hd, Equiv.trans_apply, Equiv.apply_symm_apply]

end EvenFibers

end OAI.NumberTheory.ABC.Transport
end
end

section
-- module Solutions.OAIQ845VU.ABC_Transport_ExpansionScheduleProof
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Funding the path

At each scale `X`, with initial and final scales `L` and `Y`, set

```
σ = exp (-X / (16*s)) + exp (-L / (16*s)) * sqrt (X/Y).
```

This follows the manuscript's two terms. The first term prevents the
number of Hermite nodes from growing too quickly to keep the offsets
manageable. The second term keeps `X / σ`, which governs the height
charge, at most of order `Y sqrt (X/Y)` for fixed `L`, even if `Y` is enormous.
Both terms are summable on the geometric grid with exponentially small
(in `L`) sum, so also the leakage is exponentially small.

To absorb coarse factors, below `overhead s L` is exponential in `L`
but much smaller than the inverse initial strip error `1 / strip s L`.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Transport.Expansion

open Real (exp log sqrt)

lemma level_succ (s L : ℝ) (i : ℕ) :
    level s L (i+1) = (1 + 1 / (8*s)) * level s L i := by
  unfold level
  rw [pow_succ', mul_assoc]

namespace Large

variable {s R L : ℝ} (H : Large s R L)

include H

private lemma s_one : 1 ≤ s := (by norm_num : (1:ℝ) ≤ 10^6).trans H.s_min
private lemma s_pos : 0 < s := zero_lt_one.trans_le H.s_one
private lemma R_one : 1 ≤ R := H.s_one.trans H.bound
private lemma R_pos : 0 < R := H.s_pos.trans_le H.bound

private lemma log_overhead_large :
    1000 * R^4 ≤ L / (128*s) := by
  have hs := H.s_pos
  have hR := H.R_pos
  have h : 128000 ≤ R^3 := calc
    _ ≤ 10^6 := by norm_num
    _ ≤ R := H.s_min.trans H.bound
    _ ≤ R^3 := le_self_pow₀ H.R_one (by decide)
  rw [le_div_iff₀ (by positivity)]
  calc
    1000 * R^4 * (128*s) = 128000 * R^4 * s := by ring
    _ ≤ R^3 * R^4 * R := by gcongr; exact H.bound
    _ = R^8 := by ring
    _ ≤ L := H.initial

private lemma base_bound {k : ℕ} (hk : k ≤ 4) :
    1000 * s^k ≤ L / (128*s) := by
  refine le_trans ?_ H.log_overhead_large
  gcongr
  exact (pow_le_pow_right₀ H.s_one hk).trans (pow_le_pow_left₀ H.s_pos.le H.bound _)

private lemma overhead_large :
    1000 * R^4 ≤ overhead s L :=
  H.log_overhead_large.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

private lemma overhead_bound {k : ℕ} (hk : k ≤ 4) :
    1000 * s^k ≤ overhead s L :=
  (H.base_bound hk).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

private lemma overhead_one : 1 ≤ overhead s L := by
  have := H.overhead_bound (show 0 ≤ 4 by decide)
  norm_num at this
  exact (by norm_num : (1:ℝ) ≤ 1000).trans this

private lemma word_bound : exp (s^2) ≤ overhead s L := by
  rw [overhead, Real.exp_le_exp]
  exact (le_mul_of_one_le_left (sq_nonneg _) (by norm_num : (1:ℝ) ≤ 1000)).trans
    (H.base_bound (by decide))

private lemma L_min : 2 ≤ L := calc
  (2:ℝ) ≤ s := (by norm_num : (2:ℝ) ≤ 10^6).trans H.s_min
  _ ≤ R := H.bound
  _ ≤ R^8 := le_self_pow₀ H.R_one (by decide)
  _ ≤ L := H.initial

private lemma L_pos : 0 < L := zero_lt_two.trans_le H.L_min

private lemma strip_suppresses :
    strip s L * overhead s L ≤ 1 := by
  rw [strip, overhead, ← Real.exp_add, Real.exp_le_one_iff]
  have hs := H.s_pos
  field_simp
  linarith [H.L_pos]

private lemma leak_budget :
    overhead s L ^ 3 * strip s L ≤ exp (-L / (64*s)) := by
  rw [strip, overhead, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  have hs := H.s_pos
  push_cast
  field_simp
  linarith [H.L_pos]

private lemma charge_budget :
    overhead s L ^ 3 / strip s L ≤ exp L := by
  rw [strip, overhead, ← Real.exp_nat_mul, ← Real.exp_sub, Real.exp_le_exp]
  have hs := H.s_pos
  push_cast
  field_simp
  nlinarith [H.L_pos, H.s_one]

/- Pointwise constraints and one-step bills. We use overhead² at one
scale (one factor pays coarse algebraic constants, one pays word length),
reserving a third overhead factor to pay for summation. -/

private lemma sigma_small {a σ : ℝ} (apos : 0 < a) (ha : 1 / a ≤ R)
    (hσ : σ ≤ 2 * strip s L) : σ ≤ a / (2 * s^3) := by
  have hs := H.s_pos
  have hb := H.bound
  have hR := H.R_pos
  have hd : 0 < strip s L := Real.exp_pos _
  rw [le_div_iff₀ (by positivity), ← div_le_one apos]
  calc
    σ * (2 * s^3) / a = σ * (2 * s^3) * (1 / a) := by ring
    _ ≤ 2 * strip s L * (2 * s^3) * (1 / a) := by gcongr
    _ ≤ 2 * strip s L * (2 * R^3) * R := by gcongr
    _ = strip s L * (4 * R^4) := by ring
    _ ≤ strip s L * (1000 * R^4) := by gcongr; norm_num
    _ ≤ strip s L * overhead s L :=
        mul_le_mul_of_nonneg_left H.overhead_large hd.le
    _ ≤ 1 := H.strip_suppresses

private lemma offsets {X σ : ℝ} (hX : L ≤ X) (hσ : strip s X ≤ σ) :
    12 * s^2 / σ^2 ≤ exp (X/4) := by
  have hs := H.s_pos
  have hd : 0 < strip s X := Real.exp_pos _
  calc
    12 * s^2 / σ^2 ≤ 1000 * s^2 / strip s X ^ 2 := by gcongr; norm_num
    _ ≤ overhead s L / strip s X ^ 2 := by
        gcongr
        exact H.overhead_bound (by decide)
    _ ≤ exp (X/4) := by
        rw [overhead, strip, ← Real.exp_nat_mul, ← Real.exp_sub, Real.exp_le_exp]
        push_cast
        field_simp
        nlinarith [H.s_one, H.L_pos.trans_le hX]

private lemma leakage {a X σ N : ℝ} (apos : 0 < a) (ha : 1 / a ≤ R)
    (hσ : strip s X ≤ σ) (hcap : N ≤ exp (s^2)) :
    N * fee s a X σ + strip s X ≤ overhead s L ^ 2 * σ := by
  have hs := H.s_pos
  have hb := H.bound
  have hR := H.R_pos
  have dpos : 0 < strip s X := Real.exp_pos _
  have spos := dpos.trans_le hσ
  have fpos : 0 < fee s a X σ := by unfold fee; positivity
  have opos : 0 < overhead s L := Real.exp_pos _
  have he : 3 + 10 * R^4 ≤ overhead s L := by
    refine le_trans ?_ H.overhead_large
    linarith [one_le_pow₀ H.R_one (n := 4)]
  calc
    _ ≤ overhead s L * fee s a X σ + overhead s L * strip s X :=
      add_le_add (mul_le_mul_of_nonneg_right (hcap.trans H.word_bound) fpos.le)
        (le_mul_of_one_le_left dpos.le H.overhead_one)
    _ = overhead s L * (3 * strip s X + 10 * s^3 * σ * (1 / a)) := by
        unfold fee
        ring
    _ ≤ overhead s L * (3 * σ + 10 * R^3 * σ * R) := by gcongr
    _ = overhead s L * (3 + 10 * R^4) * σ := by ring
    _ ≤ overhead s L * overhead s L * σ := by gcongr
    _ = overhead s L ^ 2 * σ := by rw [sq]

private lemma charge_le {X σ q m ν : ℝ}
    (hX : L ≤ X) (hσ : strip s X ≤ σ) (hq : 0 ≤ q) (hm : 0 ≤ m) (hν : 0 ≤ ν)
    (hnodes : m ≤ 12 * s^2 / σ^2) (hsamples : ν ≤ σ * q) :
    charge X m ν ≤ overhead s L * q * (X / σ) := by
  have hx := H.L_min.trans hX
  have xpos := zero_lt_two.trans_le hx
  have hm' : m ≤ exp (2*X) := by
    refine (hnodes.trans (H.offsets hX hσ)).trans (Real.exp_le_exp.mpr ?_)
    linarith
  have hlog : log (2 + m + exp (2 * X)) ≤ 3 * X := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    calc
      _ ≤ 3 * exp (2 * X) := by linarith [Real.add_one_le_exp (2*X)]
      _ ≤ exp X * exp (2 * X) := by
        gcongr
        linarith [Real.add_one_le_exp X]
      _ = exp (3 * X) := by rw [← Real.exp_add]; ring_nf
  have spos : 0 < σ := (show 0 < strip s X from Real.exp_pos _).trans_le hσ
  have bound : 360 * s^2 ≤ overhead s L :=
    (mul_le_mul_of_nonneg_right (by norm_num : (360:ℝ) ≤ 1000) (sq_nonneg _)).trans
      (H.overhead_bound (by decide))
  calc
    charge X m ν ≤ 10 * m * ν * (3 * X) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ 10 * (12 * s^2 / σ^2) * (σ * q) * (3 * X) := by gcongr
    _ = 360 * s^2 * q * (X / σ) := by field_simp <;> ring
    _ ≤ overhead s L * q * (X / σ) := by gcongr

private lemma funded {a X Y w : ℝ}
    (apos : 0 < a) (ha : 1 / a ≤ R)
    (hX : L ≤ X) (hY : X ≤ Y) (hw : w = sqrt (X / Y)) :
    Funded s a X (strip s X + strip s L * w)
      (overhead s L ^ 2 * (Y / strip s L) * w)
      (overhead s L ^ 2 * (strip s X + strip s L * w)) := by
  let σ := strip s X + strip s L * w
  have xs := H.L_pos.trans_le hX
  have ys := xs.trans_le hY
  have ds : 0 < strip s L := Real.exp_pos _
  have dx : 0 < strip s X := Real.exp_pos _
  have wp : 0 < w := hw.symm ▸ Real.sqrt_pos.2 (by positivity)
  have wu : w ≤ 1 := by rw [hw, Real.sqrt_le_one]; exact (div_le_one ys).mpr hY
  have hs := H.s_pos
  have hσ : strip s X ≤ σ := le_add_of_nonneg_right (by positivity)
  have sp := dx.trans_le hσ
  have σu : σ ≤ 2 * strip s L := by
    rw [two_mul]
    refine add_le_add ?_ (mul_le_of_le_one_right ds.le wu)
    unfold strip
    gcongr

  refine ⟨?_, sp, H.sigma_small apos ha σu, ?_, H.offsets hX hσ, ?_, ?_⟩
  · exact (pow_le_pow_left₀ hs.le H.bound 4).trans
      ((pow_le_pow_right₀ H.R_one (show 4 ≤ 8 by decide)).trans (H.initial.trans hX))
  · have ov : 2 ≤ overhead s L := by
      have := H.overhead_bound (show 0 ≤ 4 by decide)
      norm_num at this
      linarith
    refine σu.trans ?_
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left ov ds.le).trans H.strip_suppresses
  · intro N q m ν hN hcap hq hm hν hnodes hsamples
    -- The square-root term in σ pays enough even when X is huge.
    have rat : X / σ ≤ Y / strip s L * w := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ sp ds]
      have ws : w^2 = X / Y := hw.symm ▸ Real.sq_sqrt (by positivity)
      have eq : Y * w^2 = X := by rw [ws]; field_simp
      calc
        X * strip s L = Y * w * (strip s L * w) := by linear_combination -strip s L * eq
        _ ≤ Y * w * σ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left dx.le) (by positivity)
    have op : 0 < overhead s L := Real.exp_pos _
    have cap := hcap.trans H.word_bound
    calc
      _ ≤ N * (overhead s L * q * (X / σ)) :=
        mul_le_mul_of_nonneg_left (H.charge_le hX hσ hq hm hν hnodes hsamples) hN
      _ ≤ overhead s L * (overhead s L * q * (Y / strip s L * w)) := by gcongr
      _ = _ := by ring
  · intro N _ hcap
    exact H.leakage apos ha hσ hcap

/- Summing over scales: strip errors decay by a factor of 2, and
the square-root terms grow geometrically with last term 1. -/

private lemma level_mono : Monotone (level s L) := by
  have hs := H.s_pos
  intro i j hij
  unfold level
  apply mul_le_mul_of_nonneg_right _ H.L_pos.le
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hij

private lemma le_level (i : ℕ) : L ≤ level s L i := by
  have := H.level_mono (Nat.zero_le i)
  simpa only [level, pow_zero, one_mul] using this

private lemma strip_step (i : ℕ) :
    2 * strip s (level s L (i+1)) ≤ strip s (level s L i) := by
  have hs := H.s_pos
  have h : 128 * s^2 ≤ level s L i := by
    refine (le_trans ?_ (H.base_bound (show 2 ≤ 4 by decide))).trans ?_
    · gcongr; norm_num
    · exact (div_le_self H.L_pos.le
        (one_le_mul_of_one_le_of_one_le (by norm_num) H.s_one)).trans (H.le_level i)
  rw [level_succ]
  calc
    _ ≤ exp 1 * strip s ((1 + 1 / (8*s)) * level s L i) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [strip, strip, ← Real.exp_add, Real.exp_le_exp]
      field_simp
      linarith

private lemma sum_strip (j : ℕ) :
    (∑ i ∈ Finset.range j, strip s (level s L i)) ≤ 2 * strip s L := by
  let f (i : ℕ) := 2 * strip s (level s L i)
  calc
    _ ≤ ∑ i ∈ Finset.range j, (f i - f (i+1)) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      unfold f
      linarith [H.strip_step i]
    _ = f 0 - f j := Finset.sum_range_sub' f j
    _ ≤ _ := by
      unfold f
      rw [show level s L 0 = L from by simp [level]]
      exact sub_le_self _ (mul_nonneg (by norm_num) (Real.exp_pos _).le)

private lemma sqrt_step (Y : ℝ) (i : ℕ) :
    sqrt (level s L i / Y) ≤
      32*s * sqrt (level s L (i+1) / Y) - 32*s * sqrt (level s L i / Y) := by
  have hs := H.s_pos
  have a : 1 + 1 / (32*s) ≤ sqrt (1 + 1 / (8*s)) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    field_simp
    linarith [H.s_one]
  have b : 1 ≤ 32*s * sqrt (1 + 1 / (8*s)) - 32*s := by
    rw [← le_sub_iff_add_le'] at a
    rw [div_le_iff₀ (by positivity)] at a
    linarith
  rw [level_succ, mul_div_assoc, Real.sqrt_mul (by positivity)]
  rw [← mul_assoc, ← sub_mul]
  exact le_mul_of_one_le_left (Real.sqrt_nonneg _) b

private lemma sum_sqrt (j : ℕ) :
    (∑ i ∈ Finset.range j, sqrt (level s L i / level s L j)) ≤ 32*s := by
  have hs := H.s_pos
  let f (i : ℕ) := 32*s * sqrt (level s L i / level s L j)
  calc
    _ ≤ ∑ i ∈ Finset.range j, (f (i+1) - f i) :=
      Finset.sum_le_sum (fun i _ => H.sqrt_step _ i)
    _ = f j - f 0 := Finset.sum_range_sub f j
    _ ≤ 32*s := by
      unfold f
      rw [div_self (H.L_pos.trans_le (H.le_level j)).ne', Real.sqrt_one, mul_one]
      exact sub_le_self _ (by positivity)

private lemma schedule {a : ℝ} (apos : 0 < a) (ha : 1 / a ≤ R) (j : ℕ) :
    ScheduledWithLowerBound s a L j := by
  let Y := level s L j
  let w (i : ℕ) := sqrt (level s L i / Y)
  let σ (i : ℕ) := strip s (level s L i) + strip s L * w i
  have yp : 0 < Y := H.L_pos.trans_le (H.le_level j)
  have dp : 0 < strip s L := Real.exp_pos _
  have wo : (∑ i ∈ Finset.range j, w i) + 2 ≤ overhead s L := by
    refine le_trans ?_ (H.overhead_bound (show 1 ≤ 4 by decide))
    rw [pow_one]
    have hw : (∑ i ∈ Finset.range j, w i) ≤ 32*s := H.sum_sqrt j
    linarith [H.s_one]
  refine ⟨σ, fun i => overhead s L ^ 2 * (Y / strip s L) * w i,
    fun i => overhead s L ^ 2 * σ i, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ => le_add_of_nonneg_left (Real.exp_pos _).le
  · intro i hi
    exact H.funded apos ha (H.le_level i) (H.level_mono hi.le) rfl
  · rw [← Finset.mul_sum]
    calc
      _ ≤ overhead s L ^ 2 * (Y / strip s L) * overhead s L := by
        gcongr; linarith
      _ = Y * (overhead s L ^ 3 / strip s L) := by ring
      _ ≤ Y * exp L := mul_le_mul_of_nonneg_left H.charge_budget yp.le
  · rw [← Finset.mul_sum]
    have hσ : (∑ i ∈ Finset.range j, σ i) ≤ overhead s L * strip s L := by
      unfold σ
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      calc
        _ ≤ 2 * strip s L + strip s L * ∑ i ∈ Finset.range j, w i := by
          gcongr
          exact H.sum_strip j
        _ = ((∑ i ∈ Finset.range j, w i) + 2) * strip s L := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right wo dp.le
    refine le_trans ?_ H.leak_budget
    rw [pow_succ _ 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left hσ (sq_nonneg _)

end Large

/-- The budgets can be chosen with a lower bound on each interpolation parameter. -/
theorem scheduled_with_lower_bound {s a R L : ℝ} (hs : 10^6 ≤ s) (apos : 0 < a)
    (hsR : s ≤ R) (ha : 1 / a ≤ R) (hL : R^8 ≤ L) (j : ℕ) :
    ScheduledWithLowerBound s a L j :=
  Large.schedule ⟨hs, hsR, hL⟩ apos ha j

/-- The required budgets exist, with explicit thresholds. -/
theorem scheduled {s a R L : ℝ} (hs : 10^6 ≤ s) (apos : 0 < a)
    (hsR : s ≤ R) (ha : 1 / a ≤ R) (hL : R^8 ≤ L) (j : ℕ) :
    Scheduled s a L j := by
  obtain ⟨σ, h, ℓ, _, budgets⟩ := scheduled_with_lower_bound hs apos hsR ha hL j
  exact ⟨σ, h, ℓ, budgets⟩

end OAI.NumberTheory.ABC.Transport.Expansion
end
end

section
-- module Solutions.OAIQ845VU.ABC_Transport_Ride
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transport between concrete lists (Section 7.1)

Composition, matching, reindexing and batching. See `ABC.Transport.Shuttle`
for the length-flexible API.
-/

section

namespace OAI.NumberTheory.ABC.Transport

open Decoder

variable {G ι κ : Type} [Fintype ι] [Fintype κ] {x y z : ι → G} {h h' ℓ ℓ' : ℝ}

section

variable [Mul G] {P : PacketSys G}

namespace Ride

theorem refl (P : PacketSys G) (x : ι → G) : Ride P x x 0 0 := by
  apply of_match
  exact ⟨.refl _, by simp⟩

end Ride

end

end OAI.NumberTheory.ABC.Transport
end
end

section
-- module Solutions.OAIQ845VU.ABC_Transport_Shuttle
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transport with flexible indexing

Final API for Section 7.1. A `Shuttle` between lists can carry us between any of
their expansions of suitable common length. Construct it from one concrete `Ride`
using `Shuttle.of_ride`. Compose shuttles via `Shuttle.trans`.

`Routing.Shuttle` extends the construction to other transport relations and
height budgets. Effective abc uses it to control folding modulo primes.
-/

section

namespace OAI.NumberTheory.ABC.Transport

open Decoder

section General

variable {G H ι κ τ : Type} [Mul G] [AddCommMonoid H] [Preorder H]
    [Fintype ι] [Fintype κ] [Fintype τ] {h h' : H} {ℓ ℓ' : ℝ} {D E : ℕ}

variable {R : Routing G H}

theorem Routing.refl (R : Routing G H) (x : ι → G) : R.ride x x 0 0 :=
  R.of_match ⟨.refl _, by simp⟩

/-- Repeat a ride in parallel along an even-fiber map. -/
theorem Routing.pullback (R : Routing G H) {x y : ι → G} (t : R.ride x y h ℓ)
    {f : κ → ι} (hf : EvenFibers f) :
    R.ride (x ∘ f) (y ∘ f) h ℓ := by
  obtain ⟨e, he⟩ := hf.exists_prod
  let d := Fintype.card κ / Fintype.card ι
  have u : R.ride (fun i : Fin d × ι => x i.2) (fun i => y i.2) h ℓ :=
    R.batch fun _ => t
  have : f = fun j => (e j).1 := funext fun j => (he j).symm
  rw [this]
  exact R.reindex u (e.trans (.prodComm _ _)) (e.trans (.prodComm _ _))

namespace Routing.Shuttle

variable {x : ι → G} {y : κ → G}

/-- One pair of equal-length expansions suffices. -/
theorem of_ride [Nonempty τ] {f : τ → ι} {g : τ → κ}
    (hf : EvenFibers f) (hg : EvenFibers g) (t : R.ride (x ∘ f) (y ∘ g) h ℓ) :
    Routing.Shuttle R x y h ℓ (Fintype.card τ) := by
  refine ⟨Fintype.card_pos, hf.dvd, hg.dvd, ?_⟩
  intro σ _ f' g' hd hf' hg'
  obtain ⟨a, ha⟩ := EvenFibers.exists_of_dvd hd
  obtain ⟨e, he⟩ := hf'.exists_perm (hf.comp ha)
  obtain ⟨d, hd⟩ := hg'.exists_perm (hg.comp ha)
  rw [funext he, funext hd]
  exact R.reindex (R.pullback t ha) e d

theorem mono (t : Routing.Shuttle R x y h ℓ D) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Routing.Shuttle R x y h' ℓ' D :=
  ⟨t.pos, t.left, t.right, fun hd hf hg => R.mono (t.ride hd hf hg) hh hl⟩

theorem enlarge (t : Routing.Shuttle R x y h ℓ D) (hE : 0 < E) (hd : D ∣ E) :
    Routing.Shuttle R x y h ℓ E :=
  ⟨hE, t.left.trans hd, t.right.trans hd, fun he => t.ride (hd.trans he)⟩

/-- Compose at fixed length-divisibility parameter. -/
theorem trans_same {z : τ → G} (t : Routing.Shuttle R x y h ℓ D)
    (u : Routing.Shuttle R y z h' ℓ' D) :
    Routing.Shuttle R x z (h + h') (ℓ + ℓ') D := by
  refine ⟨t.pos, t.left, u.right, ?_⟩
  intro σ _ f g hd hf hg
  obtain ⟨a, ha⟩ := EvenFibers.exists_of_dvd (t.right.trans hd)
  exact R.trans (t.ride hd hf ha) (u.ride hd ha hg)

/-- Compose by multiplying length-divisibility parameters. -/
theorem trans {z : τ → G} (t : Routing.Shuttle R x y h ℓ D)
    (u : Routing.Shuttle R y z h' ℓ' E) :
    Routing.Shuttle R x z (h + h') (ℓ + ℓ') (D * E) := by
  have hDE := Nat.mul_pos t.pos u.pos
  exact (t.enlarge hDE (dvd_mul_right _ _)).trans_same (u.enlarge hDE (dvd_mul_left _ _))

end Routing.Shuttle

end General

/-! ## Specialization to integer transport matrices -/

variable {G ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    {h h' ℓ ℓ' : ℝ} {D E : ℕ}

section

variable [Mul G] {P : PacketSys G}

/-- View an ordinary shuttle as a shuttle for the ordinary routing. -/
theorem Shuttle.toRouting {x : ι → G} {y : κ → G} (t : Shuttle P x y h ℓ D) :
    Routing.Shuttle (Routing.plain P) x y h ℓ D :=
  ⟨t.pos, t.left, t.right, t.ride⟩

/-- Forget the abstract routing when it comes from ordinary rides. -/
theorem Routing.Shuttle.toShuttle {x : ι → G} {y : κ → G}
    (t : Routing.Shuttle (Routing.plain P) x y h ℓ D) :
    Transport.Shuttle P x y h ℓ D :=
  ⟨t.pos, t.left, t.right, t.ride⟩

namespace Shuttle

variable {x : ι → G} {y : κ → G}

/-- One pair of equal-length expansions suffices. -/
theorem of_ride [Nonempty τ] {f : τ → ι} {g : τ → κ}
    (hf : EvenFibers f) (hg : EvenFibers g) (t : Ride P (x ∘ f) (y ∘ g) h ℓ) :
    Shuttle P x y h ℓ (Fintype.card τ) :=
  (Routing.Shuttle.of_ride (R := Routing.plain P) hf hg t).toShuttle

/-- No expansion needed. -/
theorem of_ride_self [Nonempty ι] {w : ι → G} (t : Ride P x w h ℓ) :
    Shuttle P x w h ℓ (Fintype.card ι) :=
  of_ride EvenFibers.id EvenFibers.id t

theorem refl [Nonempty ι] (P : PacketSys G) (x : ι → G) :
    Shuttle P x x 0 0 (Fintype.card ι) :=
  of_ride_self (Ride.refl P x)

theorem mono (t : Shuttle P x y h ℓ D) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Shuttle P x y h' ℓ' D :=
  (t.toRouting.mono hh hl).toShuttle

/-- Compose by multiplying length-divisibility parameters. -/
theorem trans {z : τ → G} (t : Shuttle P x y h ℓ D)
    (u : Shuttle P y z h' ℓ' E) :
    Shuttle P x z (h + h') (ℓ + ℓ') (D * E) :=
  (t.toRouting.trans u.toRouting).toShuttle

end Shuttle

end

end OAI.NumberTheory.ABC.Transport
end
end

section
-- module Solutions.OAIQ845VU.ABC_Transport_ExpansionPath
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Building the transport path (§7.4)

For one step of the geometric grid, a word of simple-root moves reaches
each mask in the larger box. We index simultaneously by smaller and larger
box masks `g` and `u`, with an extra index for Hermite samples.

To follow the word to `u`, always start from `g`. By choice of the word,
the distribution at any prefix is insensitive (up to small matching
loss) to appending a short simple-root move. Thus, at each letter we may
temporarily append the node offsets required by the Hermite ride.

Finally, match the endpoints (`g * u`) to the larger box itself,
insensitive to left multiplication by `g`.

Iteration uses the budgets from `Schedule`. The word argument applies
to any routing, including the folded transports in effective abc.
-/

namespace OAI.NumberTheory.ABC.Transport.Expansion

open Decoder Filter
open Real (exp log)

section Word

variable {C : Type} [AddCommMonoid C] [Preorder C]

private lemma batch_right {H : Type} [Group H] {R : Routing H C}
    {A B : Type} [Fintype A] [Fintype B]
    {x y : A × B → H} {h : C} {ℓ : ℝ}
    (hb : ∀ b, R.ride (fun a => x (a,b)) (fun a => y (a,b)) h ℓ) :
    R.ride x y h ℓ := by
  have r : R.ride (x ∘ Prod.swap) (y ∘ Prod.swap) h ℓ :=
    R.batch hb
  exact R.reindex r (Equiv.prodComm A B) (Equiv.prodComm A B)

variable (boxes : BoxTheorems)
variable {s : ℕ} {R : Routing (G s ℤ) C}
variable {J : Type} [Fintype J]

variable {node : J → ℤ} {X : ℝ} {h : C} {ℓ : ℝ}

/-- Traverse one letter. Insert the node offsets via a match, apply
Hermite in blocks, and remove the offsets via another match. -/
private lemma letter
    (lines : Lines R node X h ℓ)
    (i : Fin s) (t : ℤ) (ht : |(t : ℝ)| ≤ exp (2 * X))
    (x y : Box s X → G s ℤ)
    (hxy : ∀ g, y g = x g * simple i t)
    (hx : ∀ j, Match x (fun g => x g * simple i (node j)) (strip s X))
    (hy : ∀ j, Match y (fun g => y g * simple i (node j)) (strip s X)) :
    R.ride (fun gj : Box s X × J => x gj.1) (fun gj => y gj.1)
      h (strip s X + ℓ + strip s X) := by
  let withOffset (z : Box s X → G s ℤ) (gj : Box s X × J) :=
    z gj.1 * simple i (node gj.2)

  have into : R.ride (fun gj => x gj.1) (withOffset x) 0 (strip s X) :=
    batch_right (fun j => R.of_match (hx j))
  have along : R.ride (withOffset x) (withOffset y) h ℓ := by
    apply R.batch
    intro g
    change R.ride (fun j => x g * simple i (node j)) (fun j => y g * simple i (node j)) h ℓ
    rw [hxy]
    exact lines.ride i (x g) t ht
  have out : R.ride (withOffset y) (fun gj => y gj.1) 0 (strip s X) :=
    batch_right (fun j => R.of_match (hy j).symm)
  simpa only [zero_add, add_zero] using R.trans (R.trans into along) out

include boxes

variable {Y : ℝ}

/-- Follow a word reaching one large-box mask `u`. -/
private lemma word (hs : 1000 ≤ s) (hX : (s : ℝ)^4 ≤ X)
    (hY : Y = (1 + 1 / (8 * (s : ℝ))) * X) (lines : Lines R node X h ℓ)
    (u : Box s Y) :
    R.ride (fun gj : Box s X × J => gj.1.val)
      (fun gj => gj.1.val * u.val)
      (wordLength s • h)
      (wordLength s * (strip s X + ℓ + strip s X)) := by
  obtain ⟨F, h0, hend, steps, stable⟩ := boxes.exists_word hs hX hY u
  rw [← hend]
  generalize wordLength s = k
  induction k with
  | zero =>
    simp only [h0, mul_one, Nat.cast_zero, zero_mul, zero_smul]
    exact R.refl _
  | succ k ih =>
    obtain ⟨i, t, ht, step⟩ := steps k
    simp only [Nat.cast_succ, add_mul, one_mul, succ_nsmul]
    refine R.trans ih ?_
    exact letter lines i t ht
      (fun g => g.val * F k) (fun g => g.val * F (k+1))
      (fun g => by rw [step, mul_assoc])
      (fun j => stable k i _ (lines.small j))
      (fun j => stable (k+1) i _ (lines.small j))

/-- Batch over all large masks; remove the small mask by matching;
realize as shuttle for flexible lists. -/
lemma word_shuttle [Nonempty J] (hs : 1000 ≤ s) (hX : (s : ℝ)^4 ≤ X)
    (hY : Y = (1 + 1 / (8 * (s : ℝ))) * X) (lines : Lines R node X h ℓ) :
    Routing.Shuttle R (fun g : Box s X => g.val) (fun u : Box s Y => u.val)
      (wordLength s • h)
      (wordLength s * (strip s X + ℓ + strip s X) + strip s X)
      (Fintype.card (Box s Y × Box s X × J)) := by
  let start (ugj : Box s Y × Box s X × J) := ugj.2.1.val
  let mid (ugj : Box s Y × Box s X × J) := ugj.2.1.val * ugj.1.val
  let stop (ugj : Box s Y × Box s X × J) := ugj.1.val
  have follow : R.ride start mid
      (wordLength s • h) (wordLength s * (strip s X + ℓ + strip s X)) :=
    R.batch (word boxes hs hX hY lines)
  have matchEnd : R.ride mid stop 0 (strip s X) :=
    batch_right (fun gj => R.of_match (boxes.match_mul hs hX hY gj.1))
  apply Routing.Shuttle.of_ride
    (f := Prod.fst ∘ Prod.snd) (g := Prod.fst)
    (EvenFibers.comp EvenFibers.fst EvenFibers.snd) EvenFibers.fst
  simpa only [add_zero] using! R.trans follow matchEnd

end Word

section Path

variable (boxes : BoxTheorems) (lines : Hermite.Spec)
variable {s : ℕ} (hs : 1000 ≤ s) {a : ℝ} (apos : 0 < a) (amax : a ≤ 1 / 4)

include boxes lines hs apos amax

private lemma step {X Y σ h ℓ : ℝ}
    (hY : Y = (1 + 1 / (8 * (s : ℝ))) * X)
    (budget : Funded s a X σ h ℓ) :
    ∀ᶠ q : ℕ in atTop, ∀ P : PacketSys (G s ℤ), P.Strong a q →
      ∃ D : ℕ, D ≤ q^2 ∧
        Shuttle P (fun g : Box s X => g.val) (fun u : Box s Y => u.val)
          (q * h) ℓ D := by
  have room : ∀ᶠ q : ℕ in atTop,
      (Fintype.card (Box s Y) : ℝ) * (Fintype.card (Box s X) * exp (X/4)) ≤ q :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [lines (by omega : 2 ≤ s) apos amax budget.pos budget.small, room]
    with q hermite hq
  intro P hP
  obtain ⟨m, ν, mp, νp, nodes, samples, moves⟩ := hermite P hP
  have : Nonempty (Fin m) := ⟨⟨0, mp⟩⟩
  have : Nonempty (Fin ν) := ⟨⟨0, νp⟩⟩
  have mb := nodes.trans budget.offsets
  have hlines : Lines (Routing.plain P) (fun j : Fin m × Fin ν => (j.1.val : ℤ))
      X (charge X m ν) (10 * (s : ℝ)^3 * σ / a) := by
    constructor
    · intro j
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact le_trans (Nat.cast_le.mpr j.1.isLt.le) mb
    · intro i x t ht
      have r := moves i x t
      simp only [simple_add, ← mul_assoc] at r
      refine Ride.mono r ?_ le_rfl
      unfold charge
      gcongr
  have ride := word_shuttle boxes hs budget.scale hY hlines
  refine ⟨_, ?_, Shuttle.mono ride.toShuttle ?_ ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    have νb : (ν : ℝ) ≤ q :=
      samples.trans (mul_le_of_le_one_left (by positivity) budget.tiny)
    rw [← Nat.cast_le (α := ℝ)]
    push_cast
    calc
      _ ≤ Fintype.card (Box s Y) * (Fintype.card (Box s X) * (exp (X/4) * q)) := by
        gcongr
      _ ≤ (q : ℝ)^2 := by
        rw [← mul_assoc (Fintype.card (Box s X) : ℝ), ← mul_assoc, sq]
        gcongr
  · rw [nsmul_eq_mul]
    exact budget.height (by positivity) (boxes.wordLength_le hs)
      (by positivity) (by positivity) (by positivity) nodes samples
  · exact budget.leakage (by positivity) (boxes.wordLength_le hs)

private lemma path {L : ℝ} {σ h ℓ : ℕ → ℝ} (j : ℕ)
    (budget : ∀ i < j, Funded s a (level s L i) (σ i) (h i) (ℓ i)) :
    ∀ᶠ q : ℕ in atTop, ∀ P : PacketSys (G s ℤ), P.Strong a q →
      ∃ D : ℕ, D ≤ q^(1+2*j) ∧
        Shuttle P (fun g : Box s L => g.val) (fun u : Box s (level s L j) => u.val)
          (q * ∑ i ∈ Finset.range j, h i) (∑ i ∈ Finset.range j, ℓ i) D := by
  induction j with
  | zero =>
    rw [show level (s : ℝ) L 0 = L from by simp [level]]
    simp only [Nat.add_zero, pow_one, Finset.range_zero, Finset.sum_empty, mul_zero]
    filter_upwards [eventually_ge_atTop (Fintype.card (Box s L))] with q hq
    exact fun P _ => ⟨_, hq, Shuttle.refl _ _⟩
  | succ j ih =>
    have last := step boxes lines hs apos amax (level_succ (s : ℝ) L j)
      (budget j (Nat.lt_succ_self _))
    filter_upwards [ih (fun i hi => budget i (Nat.lt_succ_of_lt hi)), last] with q pre post
    intro P hP
    obtain ⟨_, size₁, ride₁⟩ := pre P hP
    obtain ⟨_, size₂, ride₂⟩ := post P hP
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add (q : ℝ)]
    refine ⟨_, ?_, Shuttle.trans ride₁ ride₂⟩
    rw [Nat.mul_succ, ← add_assoc, pow_add]
    exact Nat.mul_le_mul size₁ size₂

end Path

/-- Conclusion from box geometry and Hermite interpolation. -/
theorem of_geometry_hermite (boxes : BoxTheorems) (lines : Hermite.Spec) :
    Spec := by
  intro s a R L hs apos amax hsR ha hL j L' hL'
  change L' = level s L j at hL'
  subst L'
  have hs' : (10:ℝ)^6 ≤ s := by exact_mod_cast hs
  obtain ⟨σ, h, ℓ, pointwise, height, leak⟩ := scheduled hs' apos hsR ha hL j
  refine ⟨1 + 2*j, ?_⟩
  filter_upwards [path boxes lines (by omega) apos amax j pointwise] with q path_q
  intro P hP
  obtain ⟨_, size, ride⟩ := path_q P hP
  refine ⟨_, size, Shuttle.mono ride ?_ leak⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left height (by positivity)

end OAI.NumberTheory.ABC.Transport.Expansion
end

section
-- module Solutions.OAIQ845VU.Transcendence_Hermite
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Hermite interpolation in characteristic zero

The confluent Vandermonde system has independent rows and columns:
a polynomial of degree less than the number of jet conditions
is uniquely determined by the data and any data is realized.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Hermite

open Polynomial

variable {K ι : Type*} [Field K] [Fintype ι]

theorem sum_multiplicity_le (p : K[X]) {x : ι → K} (hx : Function.Injective x) :
    ∑ i, p.rootMultiplicity (x i) ≤ p.natDegree := by
  classical
  rw [← Finset.sum_image (f := fun a => p.rootMultiplicity a) hx.injOn]
  let s := Finset.univ.image x
  calc
    _ ≤ ∑ a ∈ s ∪ p.roots.toFinset, p.rootMultiplicity a :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun _ _ _ => Nat.zero_le _)
    _ = Multiset.card p.roots := by
      simp_rw [← count_roots]
      exact Multiset.sum_count_eq_card
        (fun a ha => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ha))
    _ ≤ _ := card_roots' _

end OAI.NumberTheory.Transcendence.Hermite
end
end
end

section
-- module Solutions.OAIQ845VU.ABC_Transport_HermiteMatrix
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integral Hermite transport matrix

This is the node-change matrix for §7 (`transport:hermite`) with a
per-node change of input basis, to keep it integral.

Taylor sampling determines a polynomial of degree less than the total number
of sample slots, over any field, provided the nodes are distinct. For each
input slot we exhibit an integral polynomial of such degree: its samples vanish
at every other input node, and the samples for its own node give an invertible
triangular block. Our matrix consists of the samples of these polynomials at
the *output* nodes; in other words this implements the node change of the manuscript
after independent mixing at each input node.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Transport.Hermite
open Polynomial

variable {R : Type*} [CommRing R] {m ν : ℕ}

lemma sample_apply (x : R) (f : R[X]) (j : Slot m ν) :
    sample x f j = (taylor (x + j.1.val) f).coeff j.2.val := rfl

variable {K : Type*} [Field K]

lemma zero_of_sample_zero
    (hinj : Function.Injective (fun j : Fin m => (j.val : K)))
    (x : K) (f : K[X]) (hd : f.degree < (↑(m * ν) : WithBot ℕ))
    (hf : sample (m := m) (ν := ν) x f = 0) :
    f = 0 := by
  by_contra hn
  rw [degree_eq_natDegree hn, Nat.cast_lt] at hd
  have hinj' : Function.Injective (fun j : Fin m => x + (j.val : K)) :=
    fun _ _ e => hinj (add_left_cancel e)
  have ha := OAI.NumberTheory.Transcendence.Hermite.sum_multiplicity_le f hinj'
  refine (ha.trans_lt hd).not_ge ?_
  calc
    m * ν = ∑ _j : Fin m, ν := by simp
    _ ≤ _ := Finset.sum_le_sum fun j _ => by
      rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply]
      by_contra! hc
      have hz := congrFun hf (j, ⟨_, hc⟩)
      exact hn ((taylor_eq_zero _ _).mp (trailingCoeff_eq_zero.mp hz))

lemma matrix_map {S : Type*} [CommRing S] (x : R) (φ : R →+* S) :
    (matrix (m := m) (ν := ν) x).map φ = matrix (φ x) := by
  ext i j
  simp only [matrix, Matrix.map_apply, Matrix.of_apply, sample_apply, ← coeff_map,
    map_taylor, fundamental, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_prod, map_X, _root_.map_add, map_natCast φ, map_C]

lemma slot_bound (j : Slot m ν) : j.2.val + (m - 1) * ν < m * ν := by
  have hm : 0 < m := j.1.pos
  calc
    _ < ν + (m - 1) * ν := Nat.add_lt_add_right j.2.isLt _
    _ = _ := by rw [← one_add_mul, show 1 + (m - 1) = m by omega]

lemma fundamental_degree (j : Slot m ν) :
    (fundamental R j).degree < ↑(m * ν) := by
  have hx (i h : ℕ) : ((X - C (i : R)) ^ h).natDegree ≤ h :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left h (natDegree_X_sub_C_le (i : R)))
  refine degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ?_)
  refine lt_of_le_of_lt ?_ (slot_bound j)
  exact natDegree_mul_le.trans (Nat.add_le_add (hx ..)
    ((natDegree_prod_le ..).trans <| (Finset.sum_le_sum fun i _ => hx i.val ν).trans (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)))

lemma fundamental_off (i j : Slot m ν) (h : i.1 ≠ j.1) :
    sample (0 : R) (fundamental R j) i = 0 := by
  have hi : i.1 ∈ Finset.univ.erase j.1 := by simpa using h
  obtain ⟨g, hg⟩ : (X - C (i.1.val : R)) ^ ν ∣ fundamental R j :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hi) _
  rw [sample_apply, zero_add, hg, taylor_mul, taylor_pow, map_sub, taylor_X,
    taylor_C, add_sub_cancel_right, coeff_X_pow_mul', ite_eq_right i.2.isLt.not_ge]

/-- Linear independence via dual functionals separating pivots of any given weight
while killing vectors of strictly higher weight. -/
lemma independent_triangle {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module K M]
    {v : ι → M} (w : ι → ℕ) (d : ι → M →ₗ[K] K)
    (diag : ∀ i, d i (v i) ≠ 0) (off : ∀ i j, i ≠ j → w i ≤ w j → d i (v j) = 0) :
    LinearIndependent K v := by
  rw [Fintype.linearIndependent_iff]
  intro g h i
  induction i using (measure w).wf.induction with
  | h i ih =>
    have hi := congrArg (d i) h
    simp only [map_sum, map_smul, map_zero, smul_eq_mul] at hi
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) ?_] at hi
    · exact (mul_eq_zero.mp hi).resolve_right (diag i)
    · intro j _ hj
      rcases lt_or_ge (w j) (w i) with hj' | hj'
      · rw [ih j hj', zero_mul]
      · rw [off i j (Ne.symm hj) hj', mul_zero]

lemma ker_sampleLT (hinj : Function.Injective (fun j : Fin m => (j.val : K))) (x : K) :
    (sampleLT (ν := ν) (m := m) x).ker = ⊥ :=
  LinearMap.ker_eq_bot'.mpr fun f h =>
    Subtype.ext (zero_of_sample_zero hinj x _ (mem_degreeLT.mp f.2) h)

lemma det_ne_zero (hinj : Function.Injective (fun j : Fin m => (j.val : K))) (x : K) :
    (matrix (m := m) (ν := ν) x).det ≠ 0 := by
  let v : Slot m ν → degreeLT K (m * ν) :=
    fun j => ⟨fundamental K j, mem_degreeLT.mpr (fundamental_degree j)⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit, Matrix.mulVec_injective_iff]
  change LinearIndependent K (sampleLT x ∘ v)
  refine LinearIndependent.map' ?_ _ (ker_sampleLT hinj x)
  refine independent_triangle (fun j => j.2.val)
    (fun j => (LinearMap.proj j).comp (sampleLT 0)) ?_ ?_
  · intro j
    change sample (0 : K) (fundamental K j) j ≠ 0
    rw [sample_apply, zero_add, fundamental, taylor_mul, taylor_pow, map_sub, taylor_X,
      taylor_C, add_sub_cancel_right, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      taylor_coeff_zero, eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    rw [eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr (hinj.ne (Finset.mem_erase.mp hi).1.symm))
  · intro i j h hj
    change sample (0 : K) (fundamental K j) i = 0
    by_cases hi : i.1 = j.1
    · rw [sample_apply, zero_add, hi, fundamental, taylor_mul, taylor_pow, map_sub,
        taylor_X, taylor_C, add_sub_cancel_right, coeff_X_pow_mul', ite_eq_right]
      exact fun h' => h (Prod.ext hi (Fin.ext (le_antisymm hj h')))
    exact fundamental_off _ _ hi

lemma det_ne_zero_int (t : ℤ) : (matrix (m := m) (ν := ν) t).det ≠ 0 := by
  let φ : ℤ →+* ℚ := Int.castRingHom ℚ
  intro h
  apply det_ne_zero (m := m) (ν := ν)
    (fun _ _ e => Fin.ext (Nat.cast_injective e)) (φ t)
  rw [← matrix_map]
  change (φ.mapMatrix _).det = 0
  rw [← φ.map_det, h, map_zero]

end OAI.NumberTheory.ABC.Transport.Hermite
end
end
end

section
-- module Solutions.OAIQ845VU.ABC_Transport_HermiteHeight
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Height of Hermite transport

Each linear factor of a basis polynomial costs at most `2 + m + |t|` as a
multiplier on the absolute coefficients after any of the translations
needed for the samples. We just pay the product over the fewer than
`m * ν` factors; passing to row sums costs at most one more such exponential.
The resulting bound works simultaneously on arbitrarily many blocks
(with `|t|` replaced by an upper bound). In contrast to the direct
node-change matrix there are no denominators to account for.
-/

namespace OAI.NumberTheory.ABC.Transport.Hermite
open Polynomial

variable {m ν : ℕ}

private lemma factor {x A B k : ℝ} {p : ℝ[X]} (hp : Bound x p B)
    (h : 1 + |x - k| ≤ A) :
    Bound x ((X - C k) * p) (A * B) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hp 0)
  intro d
  rw [taylor_mul, map_sub, taylor_X, taylor_C, add_sub_assoc, ← map_sub,
    add_mul, coeff_add, coeff_C_mul]
  refine (abs_add_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right h hB))
  rw [add_mul, one_mul, abs_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (hp _) (abs_nonneg _))
  cases d with
  | zero => simpa using hB
  | succ d => simpa only [coeff_X_mul] using hp d

private lemma factor_pow {x A k : ℝ} {p : ℝ[X]} {b : ℕ} (hp : Bound x p (A ^ b))
    (h : 1 + |x - k| ≤ A) (r : ℕ) :
    Bound x ((X - C k) ^ r * p) (A ^ (r + b)) := by
  induction r with
  | zero => simpa using hp
  | succ r ih =>
    rw [pow_succ', mul_assoc, Nat.succ_add, pow_succ']
    exact factor ih h

private lemma fundamental_bound {x A : ℝ} (h : ∀ i : Fin m, 1 + |x - i.val| ≤ A)
    (j : Slot m ν) :
    Bound x (fundamental ℝ j) (A ^ (m * ν)) := by
  have prod (s : Finset (Fin m)) :
      Bound x (∏ i ∈ s, (X - C (i.val : ℝ)) ^ ν) (A ^ (s.card * ν)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.card_empty, zero_mul, pow_zero]
      intro d
      rw [taylor_one, coeff_C]
      split <;> simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
      exact factor_pow ih (h i) ν
  intro d
  refine (factor_pow (prod _) (h j.1) j.2.val d).trans ?_
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_right₀ ((le_add_of_nonneg_right (abs_nonneg _)).trans (h j.1))
    (slot_bound j).le

lemma matrix_height (t : ℤ) (i : Slot m ν) :
    ∑ j : Slot m ν, |((matrix t i j : ℤ) : ℝ)| ≤
      Real.exp (10 * m * ν * Real.log (2 + m + |(t : ℝ)|)) := by
  let A := 2 + (m : ℝ) + |(t : ℝ)|
  have hA : 2 ≤ A :=
    le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (abs_nonneg _)
  have h (k : Fin m) : 1 + |(t : ℝ) + i.1.val - k.val| ≤ A := by
    have bd (j : Fin m) : (j.val : ℝ) < m := Nat.cast_lt.mpr j.isLt
    dsimp [A]
    rw [← le_sub_iff_add_le', abs_le]
    constructor
    · linarith only [bd k, Nat.cast_nonneg (α := ℝ) i.1.val, neg_le_abs (t : ℝ)]
    · linarith only [bd i.1, Nat.cast_nonneg (α := ℝ) k.val, le_abs_self (t : ℝ)]
  have unit (j : Slot m ν) : |((matrix t i j : ℤ) : ℝ)| ≤ A ^ (m * ν) := by
    change |(matrix t).map (Int.castRingHom ℝ) i j| ≤ _
    rw [matrix_map]
    exact fundamental_bound h j _
  refine (Finset.sum_le_sum fun j _ => unit j).trans ?_
  have size : ↑(m * ν) ≤ A ^ (m * ν) := by
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hA _)
    exact_mod_cast (Nat.lt_two_pow_self (n := m * ν)).le
  simp only [Finset.sum_const, Finset.card_univ, Slot, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul]
  have hpos : 0 < A := lt_of_lt_of_le (by norm_num) hA
  refine (mul_le_mul_of_nonneg_right size (pow_nonneg hpos.le _)).trans ?_
  rw [← pow_add, show (10 : ℝ) * m * ν = ↑(10 * (m * ν)) by push_cast; ring,
    Real.exp_nat_mul, Real.exp_log hpos]
  exact pow_le_pow_right₀ ((by norm_num : (1 : ℝ) ≤ 2).trans hA) (by omega)

end OAI.NumberTheory.ABC.Transport.Hermite
end

section
-- module Solutions.OAIQ845VU.ABC_Transport_HermiteLeakage
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ABC.Transport.Hermite
open Polynomial

open Module (finrank)

namespace Line

variable {K V B : Type} [Field K] [Fintype V] [Fintype B] [DecidableEq B]
  {ν D : ℕ} {η : ℝ} (L : Line K V B ν D η)

private lemma col_mem (z : ℤ) (b : B) : (L.F z).col b ∈ L.plus z :=
  L.sub z ⟨_, (L.F z).mulVec_single_one b⟩

private lemma project_col (z : ℤ) (b : B) :
    L.π.mulVecLin ((L.F z).col b) = Pi.single b 1 := by
  rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, L.left_inv,
    Matrix.one_mulVec]

variable (m : ℕ)

omit [Fintype V] in
private lemma stack_apply (t : ℤ) (f : V → degreeLT K (m * ν)) (i : Slot m ν) (v : V) :
    stack m t f i v = sample (t : K) (f v) i := rfl

omit [Fintype V] in
private lemma stack_ker (t : ℤ) (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    (stack (ν := ν) (K := K) (V := V) m t).ker = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  funext v
  exact LinearMap.ker_eq_bot'.mp (ker_sampleLT hinj (t : K)) (f v)
    (funext fun i => congrFun (congrFun hf i) v)

private lemma plusSpace_size (t : ℤ) :
    (finrank K (L.plusSpace m t) : ℝ) ≤ ↑(m * ν) * ((1 + η) * Fintype.card B) := by
  let f : (L.plusSpace m t) →ₗ[K] ((i : Slot m ν) → L.plus (t + i.1.val)) :=
    LinearMap.pi fun i =>
      ((LinearMap.proj i).comp (L.plusSpace m t).subtype).codRestrict _ fun x =>
        Submodule.mem_pi.mp x.2 i (Set.mem_univ _)
  have hi : Function.Injective f := by
    intro x y h
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  refine (Nat.cast_le.mpr (LinearMap.finrank_le_finrank_of_injective hi)).trans ?_
  rw [Module.finrank_pi_fintype, Nat.cast_sum]
  refine (Finset.sum_le_sum (fun i _ => L.size _)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp [Slot]

private lemma transported_size (t : ℤ)
    (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    finrank K (L.transported m t) ≤ finrank K (L.plusSpace m 0) := by
  have := Module.Finite.equiv (degreeLTEquiv K (m * ν)).symm
  refine (Submodule.finrank_map_le ..).trans (LinearMap.finrank_le_finrank_of_injective
    (f := (stack m 0).restrict (fun _ h => h)) ?_)
  intro _ _ h
  exact Subtype.ext (LinearMap.ker_eq_bot.mp (stack_ker m 0 hinj) (congrArg Subtype.val h))

private lemma family_mem (t : ℤ) (j : Fin (m * ν - D) × B) :
    stack m t (L.family m j) ∈ L.plusSpace m t := by
  refine Submodule.mem_pi.mpr fun i _ => ?_
  let z : ℤ := t + i.1.val
  have eq : stack m t (L.family m j) i =
      ∑ d ∈ Finset.HasAntidiagonal.antidiagonal i.2.val, (taylor (z : K) (X ^ j.1.val)).coeff d.1 •
        (fun v => (taylor (z : K) (L.w j.2 v)).coeff d.2) := by
    funext v
    simp only [stack_apply, sample_apply, family, taylor_mul, coeff_mul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, z, Int.cast_add, Int.cast_natCast]
  rw [eq]
  refine Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _ (L.samples _ _ _ ?_)
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hd
  exact lt_of_le_of_lt ((Nat.le_add_left _ _).trans_eq this) i.2.isLt

private lemma family_independent : LinearIndependent K (L.family m) := by
  let c (h : ℕ) : (V → degreeLT K (m * ν)) →ₗ[K] (V → K) :=
    ((lcoeff K h).comp (degreeLT K _).subtype).compLeft V
  have lead (j : Fin (m * ν - D) × B) : c j.1.val (L.family m j) = (L.F 0).col j.2 := by
    funext v
    change (X ^ _ * L.w _ v).coeff _ = _
    rw [coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, L.constantCoeff]
    rfl
  refine independent_triangle (fun j => j.1.val)
    (fun j => LinearMap.proj j.2 ∘ₗ L.π.mulVecLin ∘ₗ c j.1.val) ?_ ?_
  · intro j
    change L.π.mulVecLin (c _ _) _ ≠ 0
    rw [lead, L.project_col, Pi.single_eq_same]
    exact one_ne_zero
  · intro i j hij h
    change L.π.mulVecLin (c _ _) _ = 0
    rcases h.eq_or_lt with h | h
    · rw [h, lead, L.project_col, Pi.single_eq_of_ne]
      exact fun e => hij (Prod.ext (Fin.ext h) e)
    · have hz : c i.1.val (L.family m j) = 0 := by
        funext v
        exact (coeff_X_pow_mul' _ _ _).trans (ite_eq_right h.not_ge)
      rw [hz, map_zero, Pi.zero_apply]

private lemma intersection_lower (t : ℤ)
    (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    (m * ν - D) * Fintype.card B ≤ finrank K ↥(L.transported m t ⊓ L.plusSpace m t) := by
  have h := (L.family_independent m).map' (stack m t) (stack_ker m t hinj)
  have eq := finrank_span_eq_card h
  rw [Fintype.card_prod, Fintype.card_fin] at eq
  rw [← eq]
  refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨j, rfl⟩
  exact ⟨⟨_, L.family_mem m 0 j, rfl⟩, L.family_mem m t j⟩

private lemma project_joint (t : ℤ) : (L.joint m t).map (L.project m) = ⊤ := by
  apply top_unique
  intro y _
  refine ⟨(fun i => (L.F (t + i.1.val)).mulVec (y i)),
    Submodule.mem_sup_right (Submodule.mem_pi.mpr fun i _ => L.sub _ ⟨_, rfl⟩), ?_⟩
  funext i
  change L.π.mulVec ((L.F _).mulVec (y i)) = y i
  rw [Matrix.mulVec_mulVec, L.left_inv, Matrix.one_mulVec]

private lemma in_transported (t : ℤ) (j : Slot m ν) (b : B) :
    (fun i => matrix (t : K) i j • (L.F j.1.val).col b) ∈ L.transported m t := by
  let f : V → degreeLT K (m * ν) := fun v =>
    ⟨(L.F j.1.val) v b • fundamental K j,
      (degreeLT K _).smul_mem _ (mem_degreeLT.mpr (fundamental_degree _))⟩
  have entry (u : ℤ) (i : Slot m ν) :
      stack m u f i = matrix (u : K) i j • (L.F j.1.val).col b := by
    funext v
    rw [stack_apply]
    change sample _ (L.F _ v b • fundamental K j) i = _
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  refine ⟨f, Submodule.mem_comap.mpr (Submodule.mem_pi.mpr ?_), funext (entry t)⟩
  intro i _
  rw [entry, Int.cast_zero, zero_add]
  by_cases hi : i.1 = j.1
  · rw [hi]
    exact Submodule.smul_mem _ _ (L.col_mem _ _)
  · have hz : matrix (0 : K) i j = 0 := fundamental_off i j hi
    rw [hz, zero_smul]
    exact Submodule.zero_mem _

private lemma col_delta (t : ℤ) (j : Slot m ν) (b : B) :
    LinearEquiv.curry K K _ _ ((L.delta m t).col (j, b)) ∈
      L.joint m t ⊓ (L.project m).ker := by
  have eq : LinearEquiv.curry K K _ _ ((L.delta m t).col (j, b)) =
      (fun i => matrix (t : K) i j • (L.F j.1.val).col b) -
      (fun i => matrix (t : K) i j • (L.F (t + i.1.val)).col b) := by
    funext i v
    exact mul_sub _ _ _
  rw [eq]
  constructor
  · exact Submodule.sub_mem _ (Submodule.mem_sup_left (L.in_transported m t j b))
      (Submodule.mem_sup_right (Submodule.mem_pi.mpr fun i _ =>
        Submodule.smul_mem _ _ (L.col_mem _ _)))
  · apply LinearMap.mem_ker.mpr
    funext i
    change L.π.mulVecLin (_ • _ - _ • _) = 0
    rw [map_sub, map_smul, map_smul, L.project_col, L.project_col, sub_self]

private lemma rank_joint (t : ℤ) :
    (m * ν) * Fintype.card B + (L.delta m t).rank ≤ finrank K (L.joint m t) := by
  let e := LinearEquiv.curry K K (Slot m ν) V
  have h : (L.delta m t).rank ≤ finrank K ↥(L.joint m t ⊓ (L.project m).ker) := by
    rw [Matrix.rank_eq_finrank_span_cols, ← e.finrank_map_eq]
    refine Submodule.finrank_mono
      (Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_))
    rintro _ ⟨⟨j, b⟩, rfl⟩
    exact L.col_delta m t j b
  have eq := ((L.project m).domRestrict (L.joint m t)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, L.project_joint, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype,
    finrank_top, Module.finrank_pi_fintype] at eq
  simp only [Module.finrank_pi, Finset.sum_const, Finset.card_univ, Slot,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul] at eq
  exact eq ▸ Nat.add_le_add_left h _

private lemma rank_count (t : ℤ)
    (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    m * ν * Fintype.card B + (L.delta m t).rank + m * ν * Fintype.card B ≤
      finrank K (L.plusSpace m 0) + finrank K (L.plusSpace m t) + D * Fintype.card B := by
  have h := L.intersection_lower m t hinj
  rw [Nat.sub_mul] at h
  have h' := L.rank_joint m t
  unfold joint at h'
  have h'' := L.transported_size m t hinj
  have eq := (L.transported m t).finrank_sup_add_finrank_inf_eq (L.plusSpace m t)
  omega

private lemma rank_estimate (t : ℤ)
    (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    ((L.delta m t).rank : ℝ) ≤ (2 * η * (m * ν) + D) * Fintype.card B := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (L.rank_count m t hinj)
  have h₁ := L.plusSpace_size m 0
  have h₂ := L.plusSpace_size m t
  push_cast at h h₁ h₂
  linarith only [h, h₁, h₂]

/-- Leakage numerator for the Hermite matrix: cost for two packet
enlargements plus the relative degree loss for interpolation. -/
lemma rank_bound (t : ℤ)
    (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    ((discrepancy (fun j : Slot m ν => L.F j.1.val) (fun i => L.F (t + i.1.val))
      (matrix (t : K))).rank : ℝ) ≤ (2 * η * (m * ν) + D) * Fintype.card B :=
  L.rank_estimate m t hinj

end Line
end OAI.NumberTheory.ABC.Transport.Hermite
end
end

section
-- module Solutions.OAIQ845VU.ABC_Transport_HermiteMain
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Constructing the Hermite move

Apply the integral matrix and leakage lemmas from this directory with
aperture growth coming from strong packets; this proves `Hermite.Spec`.
Our node count is chosen via the aperture budget alone (rather than
defining it in terms of the multiplicity); only multiplicity grows with q.
-/

namespace OAI.NumberTheory.ABC.Transport.Hermite
open Decoder Filter

variable {s m ν q : ℕ} {a σ : ℝ}

/-- Hermite parameters with an explicit lower bound on `q`. -/
lemma choose_parameters (hs : 2 ≤ s) (ha : 0 < a) (ha' : a ≤ 1 / 4)
    (hσ : 0 < σ) (hσ' : σ ≤ a / (2 * (s : ℝ)^3)) (hq' : (s : ℝ)^3 ≤ σ * q) :
    ∃ m ν : ℕ, 0 < m ∧ 0 < ν ∧
      (m : ℝ) ≤ 12 * (s : ℝ)^2 / σ^2 ∧ Fits s a σ q m ν := by
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs1 : (1 : ℝ) ≤ s := (by norm_num : (1 : ℝ) ≤ 2).trans hs2
  have ha1 : a ≤ 1 := ha'.trans (by norm_num)
  have hσ1 : σ ≤ 1 := hσ'.trans ((div_le_self ha.le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hs1))).trans ha1)
  have hq := hs2.trans ((le_self_pow₀ hs1 (by decide)).trans hq')
  let m := ⌈2 / σ^2⌉₊
  let ν := ⌊σ * q⌋₊
  have hm : 2 / σ^2 ≤ (m : ℝ) := Nat.le_ceil _
  have hν : σ * q / 2 ≤ (ν : ℝ) := by
    have hl : σ * q < (ν : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hq, hl]
  refine ⟨m, ν, Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hm),
    Nat.cast_pos.mp (lt_of_lt_of_le (by linarith only [hq]) hν),
    ?_, hσ, hσ', hq', Nat.floor_le (by positivity), ?_⟩
  · refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    rw [div_add_one (by positivity : σ^2 ≠ 0)]
    exact div_le_div_of_nonneg_right
      (by linarith only [pow_le_one₀ hσ.le hσ1 (n := 2), one_le_pow₀ hs1 (n := 2)])
      (by positivity)
  · calc
      4 * (s : ℝ)^2 * q = 2 * 2 * (s : ℝ)^2 * q := by norm_num
      _ ≤ 2 * s * (s : ℝ)^2 * q := by gcongr
      _ = (2 * (s : ℝ)^3 * σ / 1) * (2 / σ^2 * (σ * q / 2)) := by
        field_simp
      _ ≤ (2 * (s : ℝ)^3 * σ / a) * (m * ν) := by gcongr

private lemma leakage {p : ℕ} [Fact p.Prime] (fit : Fits s a σ q m ν)
    (P : Packet (G s ℤ) p) (str : P.Strong a q) (large : m ≤ p)
    (i : Fin s) (g : G s ℤ) (t : ℤ) :
    Leaks P (fun j : Slot m ν => g * simple i (j.1.val : ℤ))
      (fun j => g * simple i (t + j.1.val)) (matrix t)
      (10 * (s : ℝ)^3 * σ / a) := by
  obtain ⟨B, hsub, hsize, hw⟩ := str.line σ fit.σpos fit.small fit.large
  choose w wd we ws using hw g i 0
  let L : Line (ZMod p) P.V P.B ν (4 * s^2 * q) (4 * (s : ℝ)^3 * σ / a) :=
    { F := fun z => P.F (g * simple i z)
      π := P.π
      left_inv := fun _ => P.left_inv _
      plus := fun z => B (g * simple i z)
      sub := fun _ => hsub _
      size := fun _ => hsize _
      w := w
      degree := wd
      constantCoeff := fun b v => by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        simpa only [Int.cast_zero] using we b v
      samples := fun b z h lh => ws b z h
        ((show (h : ℝ) + 1 ≤ ν by exact_mod_cast lh).trans fit.many) }
  have hinj : Function.Injective (fun j : Fin m => (j.val : ZMod p)) := by
    intro j k e
    have hv := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt (j.isLt.trans_le large),
        ZMod.val_natCast_of_lt (k.isLt.trans_le large)] at hv
    exact Fin.ext hv
  unfold Leaks OAI.NumberTheory.Transcendence.MatrixApprox.LowRank red
  rw [matrix_map]
  refine (L.rank_bound m t hinj).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [show Fintype.card (Slot m ν) = m * ν by simp [Slot]]
  push_cast
  exact (add_le_add_right fit.loss _).trans (le_of_eq (by ring))

/-- Good transport at all shifts, with transport matrix specified. -/
lemma Fits.good (fit : Fits s a σ q m ν) (P : PacketSys (G s ℤ))
    (str : P.Strong a q) (i : Fin s) (g : G s ℤ) (t : ℤ) :
    Good P (fun j : Slot m ν => g * simple i (j.1.val : ℤ))
      (fun j => g * simple i (t + j.1.val)) (matrix t)
      (10 * m * ν * Real.log (2 + m + |(t : ℝ)|)) (10 * (s : ℝ)^3 * σ / a) := by
  refine ⟨?_, matrix_height t, ?_⟩
  · let d₀ : DecidableEq (Slot m ν) := inferInstance
    intro d
    have hd : d = d₀ := Subsingleton.elim _ _
    subst d
    exact det_ne_zero_int t
  · filter_upwards [eventually_ge_atTop m] with p hp
    intro _ k
    simpa only [mul_assoc] using leakage fit (P p) (str p) hp i (k * g) t

theorem established : Spec := by
  intro s a σ hs ha ha' hσ hσ'
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop hσ
  filter_upwards [ht.eventually (eventually_ge_atTop ((s : ℝ)^3))] with q hq
  intro P str
  obtain ⟨m, ν, hm, hν, hcard, fit⟩ := choose_parameters hs ha ha' hσ hσ' hq
  refine ⟨m, ν, hm, hν, hcard, fit.many, fun i g t => ⟨⟨_, fit.good P str i g t⟩,
    ⟨matrix (-t), ?_⟩⟩⟩
  -- Use the move in the opposite direction, with shifted base point.
  simpa only [mul_assoc, ← simple_add, add_neg_cancel_left, Int.cast_neg, abs_neg]
    using fit.good P str i (g * simple i t) (-t)

end OAI.NumberTheory.ABC.Transport.Hermite
end

section
-- module Solutions.OAIQ845VU.ABC_Transport_ExpansionMain
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Box expansion (end of §7)
-/

namespace OAI.NumberTheory.ABC.Transport.Expansion

theorem proved : Spec :=
  of_geometry_hermite boxTheorems Hermite.established

end OAI.NumberTheory.ABC.Transport.Expansion
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_AlgebraicTransport_Coefficients
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Facts for changing coefficients

* Every truncated Witt vector over the prime field has an integer lift.
* Any reductions of the ring of integers to these Witt rings take a
  fixed nonzero algebraic integer to a unit, at all large enough primes.
-/

section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport

open OAI.NumberTheory.ABC.Witt Filter NumberField

/-- Over the prime field, Witt vectors have integral representatives. -/
theorem cast_surjective (p s : ℕ) [Fact p.Prime] :
    Function.Surjective (Int.castRingHom (W p s (ZMod p))) := by
  intro y
  let e := (TruncatedWittVector.zmodEquivTrunc p s).trans W.mathRingEquiv.symm
  obtain ⟨z, rfl⟩ := e.surjective y
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
  exact ⟨n, (map_intCast e n).symm⟩

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_AlgebraicTransport_RowCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Row costs at archimedean places
-/

section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.RowCost

open Matrix NumberField

variable {ι κ τ K : Type} [Field K]
variable [Fintype κ] {R : Matrix ι κ (𝓞 K)} {h k : ℝ}

theorem mono (hR : RowCost K R h) (hh : h ≤ k) : RowCost K R k :=
  fun v i => (hR v i).trans (Real.exp_le_exp.mpr hh)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.RowCost
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_AlgebraicTransport_Composition
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Closure properties of transports (Main, ll.2103–2160)

`Good` keeps track of estimates for a specific algebraic-integer transport matrix. We show
compatibility with matrix multiplication, reindexing and forming block diagonal
matrices. The identity matrix works for masks agreeing on a large fraction of indices.
-/

section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport

open OAI.LinearAlgebra OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Transport (discrepancy discrepancy_apply discrepancy_mul discrepancy_blockDiagonal)
open OAI.NumberTheory.ABC.Decoder NumberField Matrix OAI.NumberTheory.Transcendence.MatrixApprox Filter

variable {d s : ℕ} [NeZero s] {K A : Type} [Field K] [CommRing A] [Algebra (𝓞 K) A]
variable {ι κ : Type} [Fintype ι] [Fintype κ]

namespace Good

section

variable {P : Family d s} {x y z : ι → G d A}
  {R S : Matrix ι ι (𝓞 K)} {h h' ℓ ℓ' : ℝ}

theorem mono (t : Good K P x y R h ℓ) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Good K P x y R h' ℓ' := by
  refine ⟨t.det_ne, t.row.mono hh, ?_⟩
  filter_upwards [t.leaks] with p hp
  intro _ φ g
  apply LowRank.mono (hp φ g)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

end

/-- Leakage estimate on the original lists. -/
theorem eventually_leaks {P : Family d s} {x y : ι → G d A}
    {R : Matrix ι ι (𝓞 K)} {h ℓ : ℝ} (t : Good K P x y R h ℓ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : A →+* W p s (ZMod p)),
      Leaks (P p) (Unitriangular.map φ ∘ x) (Unitriangular.map φ ∘ y) (R.map (residue K φ)) ℓ := by
  filter_upwards [t.leaks] with p ht
  intro _ φ
  simpa only [one_mul, Function.comp_def] using ht φ 1

end Good

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_AlgebraicTransport_List
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport

open OAI.NumberTheory.ABC.Transport (Match)
open OAI.NumberTheory.ABC.Decoder NumberField

variable {d s : ℕ} [NeZero s] {K A : Type} [Field K] [CommRing A] [Algebra (𝓞 K) A]
variable {ι κ : Type} [Fintype ι] [Fintype κ] {x y z : ι → G d A} {h h' ℓ ℓ' : ℝ}

section

variable {P : Family d s}

namespace Trip

theorem mono (t : Trip K P x y h ℓ) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Trip K P x y h' ℓ' := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, t.mono hh hl⟩

end Trip

namespace Ride

theorem mono (t : Ride K P x y h ℓ) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Ride K P x y h' ℓ' :=
  ⟨t.forward.mono hh hl, t.backward.mono hh hl⟩

end Ride

end

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_AlgebraicTransport_Reindexing
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport

open OAI.NumberTheory.ABC.Transport (Match EvenFibers)
open OAI.NumberTheory.ABC.Decoder NumberField

variable {d s : ℕ} [NeZero s] {K A : Type} [Field K] [CommRing A] [Algebra (𝓞 K) A]
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    {h h' ℓ ℓ' : ℝ} {D E : ℕ}

section

variable {P : Family d s}

namespace Shuttle

variable {x : ι → G d A} {y : κ → G d A}

theorem mono (t : Shuttle K P x y h ℓ D) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Shuttle K P x y h' ℓ' D :=
  ⟨t.pos, t.left, t.right, fun hd hf hg => (t.ride hd hf hg).mono hh hl⟩

end Shuttle

end

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_AlgebraicTransport_ChangeOfRings
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Decoder.Root.elem_neg _root_.OAI.NumberTheory.ABC.Decoder.Root.elem_zero _root_.OAI.NumberTheory.ABC.Decoder.Root.map_elem _root_.OAI.NumberTheory.ABC.Decoder.central_neg _root_.OAI.NumberTheory.ABC.Decoder.central_zero _root_.OAI.NumberTheory.ABC.Decoder.entry_map _root_.OAI.NumberTheory.ABC.Decoder.entry_one _root_.OAI.NumberTheory.ABC.Decoder.map_central _root_.OAI.NumberTheory.ABC.Decoder.map_simple _root_.OAI.NumberTheory.ABC.Decoder.ofEntry_entry _root_.OAI.NumberTheory.ABC.Decoder.simple_neg _root_.OAI.NumberTheory.ABC.Decoder.simple_zero _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.NumberTheory.ABC.Witt.W.algHom_map_C _root_.OAI.NumberTheory.ABC.Witt.W.base_map _root_.OAI.NumberTheory.ABC.Witt.W.map_id _root_.OAI.NumberTheory.ABC.Witt.W.map_teich _root_.OAI.NumberTheory.ABC.Witt.WDeg.zero _root_.OAI.NumberTheory.ABC.Witt.WHomog.zero _root_.OAI.NumberTheory.ABC.Witt.WLow.zero _root_.OAI.NumberTheory.ABC.Witt.base_wx _root_.OAI.NumberTheory.ABC.Witt.constantCoeff_shift _root_.OAI.NumberTheory.ABC.Witt.expandW_C _root_.OAI.NumberTheory.ABC.Witt.expandW_X _root_.OAI.NumberTheory.ABC.Witt.map_map_map_C _root_.OAI.NumberTheory.ABC.Witt.map_map_wx _root_.OAI.NumberTheory.ABC.Witt.map_shift_wx _root_.OAI.NumberTheory.ABC.Witt.map_waeval_wx _root_.OAI.NumberTheory.ABC.Witt.shift_C _root_.OAI.NumberTheory.ABC.Witt.shift_zero _root_.OAI.NumberTheory.ABC.Witt.slot_wx _root_.OAI.NumberTheory.ABC.Witt.waeval_C _root_.OAI.NumberTheory.ABC.Witt.waeval_X _root_.OAI.NumberTheory.ABC.Witt.waeval_zero _root_.OAI.NumberTheory.ABC.Witt.waeval_zero'
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Changing rings in transport

* Extend WJ transports from integer masks over packets pulled back along
  reduction. In fact, over a prime field, every Witt mask has an integer
  representative, so simultaneous translations by any Witt mask are
  covered.
* Descend transports using masks over a localization between lists of
  algebraic integer masks. Restricting to sufficiently large primes, we
  can indeed reduce the intermediate masks.
-/

section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport

open NumberField Filter HorizontalPacket OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Decoder OAI.LinearAlgebra

variable {d s : ℕ} [NeZero s] {ι κ : Type} [Fintype ι] [Fintype κ]
variable {P : Families d s} {h ℓ : ℝ} {D : ℕ}

section Integer

variable (K R : Type) [Field K] [CharZero K] [CommRing R] [Algebra (𝓞 K) R]
  {x y : ι → G d ℤ}

theorem Good.of_int {M : Matrix ι ι ℤ} (t : OAI.NumberTheory.ABC.Transport.Good P.onInt x y M h ℓ) :
    Good K P (Unitriangular.map (Int.castRingHom R) ∘ x) (Unitriangular.map (Int.castRingHom R) ∘ y)
      (M.map (Int.castRingHom _)) h ℓ := by
  constructor
  · intro _
    change ((Int.castRingHom (𝓞 K)).mapMatrix _).det ≠ 0
    rw [← RingHom.map_det, Int.coe_castRingHom]
    exact Int.cast_ne_zero.mpr t.det_ne
  · intro v i
    simpa [InfinitePlace.map_intCast, Int.norm_eq_abs] using t.row i
  filter_upwards [t.leaks] with p hp _ φ g
  have he : (M.map (Int.castRingHom _)).map (residue K φ) = OAI.NumberTheory.ABC.Transport.red p M := by
    ext i j
    simp [OAI.NumberTheory.ABC.Transport.red]
  obtain ⟨z, rfl⟩ := Unitriangular.map_surjective (cast_surjective p s) g
  have hc : φ.comp (Int.castRingHom R) = Int.castRingHom _ := Subsingleton.elim _ _
  rw [he]
  simp only [Function.comp_apply, ← Unitriangular.map_comp, hc, ← map_mul]
  exact hp z

theorem Trip.of_int (t : OAI.NumberTheory.ABC.Transport.Trip P.onInt x y h ℓ) :
    Trip K P (Unitriangular.map (Int.castRingHom R) ∘ x) (Unitriangular.map (Int.castRingHom R) ∘ y) h ℓ := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, Good.of_int K R t⟩

theorem Ride.of_int (t : OAI.NumberTheory.ABC.Transport.Ride P.onInt x y h ℓ) :
    Ride K P (Unitriangular.map (Int.castRingHom R) ∘ x) (Unitriangular.map (Int.castRingHom R) ∘ y) h ℓ :=
  ⟨Trip.of_int K R t.forward, Trip.of_int K R t.backward⟩

/-- Integer transports over packets pulled back from Witt masks
give algebraic transports at the same costs. -/
theorem Shuttle.of_int {y : κ → G d ℤ} (t : OAI.NumberTheory.ABC.Transport.Shuttle P.onInt x y h ℓ D) :
    Shuttle K P (Unitriangular.map (Int.castRingHom R) ∘ x)
      (Unitriangular.map (Int.castRingHom R) ∘ y) h ℓ D :=
  ⟨t.pos, t.left, t.right, fun hd hf hg => Ride.of_int K R (t.ride hd hf hg)⟩

end Integer

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_FiniteObstruction_Scales
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Two scales

We capture in `Pair` the key sizes needed to build the two-stage
transport. Use scale X for the start box and scale Y for the hub box.
Both must be within the mask budgets from WJ and make leakage
sufficiently small. As in WJ, for a fixed packet group (`d` here) we can
meet these demands by choosing X, Y to have roughly appropriate powers
of the master scale parameter S. The estimates here abstract away from
the digit and polarization data of WJ's `ABC.Assembly.Plan`, and target
the leakage of Main `prop:central` at scale Y in place of the
expand–match–contract leakage.
-/

section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction

open OAI.NumberTheory.ABC Real

theorem exists_pair {d : ℕ} {S : ℝ} (hd : 0 < d) (h : 64 * d ≤ S) :
    ∃ X Y, Pair d S X Y := by
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hS : 1 ≤ S := by linarith
  set c := 1 + 1 / (8 * d : ℝ)
  have hc : 1 < c := lt_add_of_pos_right _ (by positivity)
  have hc' : c ≤ S := by
    have : 1 / (8 * d : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    dsimp [c]
    linarith
  obtain ⟨r, hl, hu⟩ := exists_nat_pow_near (one_le_pow₀ (n := 18) hS) hc
  refine ⟨S ^ 196, c ^ (r+1) * S ^ 196, hd, h, rfl, ⟨_, rfl⟩, ?_, ?_⟩
  · rw [show 214 = 18 + 196 from rfl, pow_add]
    gcongr
  · rw [show 215 = 18 + 1 + 196 from rfl, pow_add S (18+1) 196, pow_succ S 18, pow_succ c]
    gcongr

namespace Pair

variable {d : ℕ} {S X Y : ℝ} {σ : Scale}

theorem inScale (p : Pair d S X Y) : d ≤ S := by
  linarith [p.plenty]

theorem one_le (p : Pair d S X Y) : 1 ≤ S :=
  le_trans (by exact_mod_cast p.pos) p.inScale

theorem thresholdX (p : Pair d S X Y) : (S ^ 7) ^ 8 ≤ X := by
  rw [p.start, ← pow_mul]
  exact pow_le_pow_right₀ p.one_le (by decide)

theorem thresholdY (p : Pair d S X Y) : (S ^ 7) ^ 8 ≤ Y := by
  rw [← pow_mul]
  exact (pow_le_pow_right₀ p.one_le (by decide : 7*8 ≤ 214)).trans p.lo

theorem cardThreshold (p : Pair d S X Y) : (d : ℝ) ^ 4 ≤ (S ^ 7) ^ 8 := by
  rw [← pow_mul]
  exact (pow_le_pow_left₀ (by positivity) p.inScale _).trans
    (pow_le_pow_right₀ p.one_le (by decide))

theorem d_le (p : Pair d S X Y) : d ≤ S ^ 7 :=
  p.inScale.trans (le_self_pow₀ p.one_le (by decide))

theorem Y_nonneg (p : Pair d S X Y) : 0 ≤ Y :=
  le_trans (by have := p.one_le; positivity) p.lo

theorem budgetX (p : Pair d σ.S X Y) : 4 * d ^ 3 * X ≤ σ.B := by
  calc
    _ = 4 * ((d : ℝ) ^ 3 * σ.S ^ 196) := by rw [p.start, mul_assoc]
    _ ≤ 4 * (σ.S ^ 3 * σ.S ^ 196) := by
      have := σ.S_pos
      gcongr
      exact p.inScale
    _ ≤ σ.S ^ 200 := by
      rw [← pow_add]
      exact σ.mul_power_le (by norm_num) (by decide)

theorem budgetY (p : Pair d σ.S X Y) : 4 * d ^ 3 * Y ≤ σ.cmask * σ.B := by
  rw [mul_assoc, Scale.cmask, Scale.B]
  calc
    _ ≤ 4 * (σ.S ^ 3 * σ.S ^ 215) := by
      have := σ.S_pos
      have := p.Y_nonneg
      gcongr
      · exact p.inScale
      · exact p.hi
    _ ≤ _ := by
      rw [← pow_add, ← pow_add]
      exact σ.mul_power_le (by norm_num) (by decide)

theorem leakageX (p : Pair d σ.S X Y) :
    exp (-X / (64 * d)) ≤ exp (-σ.lam * σ.B) := by
  rw [exp_le_exp, neg_div, neg_mul, neg_le_neg_iff]
  have := p.pos
  have := σ.S_pos
  rw [le_div_iff₀ (by positivity), p.start]
  calc
    _ ≤ σ.lam * σ.B * σ.S :=
      mul_le_mul_of_nonneg_left p.plenty (mul_nonneg σ.lam_pos.le σ.B_pos.le)
    _ = _ := by
      rw [Scale.lam, Scale.B]
      field_simp

theorem leakageY (p : Pair d σ.S X Y) :
    8 * exp (-Y / (64 * d)) ≤ exp (-σ.kappa * σ.B) := by
  have c : 8 ≤ exp 7 := by linarith [add_one_le_exp 7]
  apply (mul_le_mul_of_nonneg_right c (exp_pos _).le).trans
  rw [← exp_add, exp_le_exp, neg_div, neg_mul, ← sub_eq_add_neg,
    sub_le_iff_le_add', ← sub_eq_add_neg, le_sub_iff_add_le]
  have := p.pos
  have := σ.S_pos
  rw [le_div_iff₀ (by positivity), Scale.kappa, Scale.B, ← pow_add]
  apply le_trans _ p.lo
  calc
    _ ≤ 8 * σ.S ^ 211 * σ.S := by
      gcongr
      · change 7 + σ.S ^ 211 ≤ _
        linarith only [one_le_pow₀ (n := 211) p.one_le]
      · exact p.plenty
    _ ≤ σ.S ^ 214 := by
      rw [mul_assoc, ← pow_succ]
      exact σ.mul_power_le (by norm_num) (by decide)

end Pair

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_FiniteObstruction_Synchronization
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeSlot _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Synchronization

Reduce connectivity to shuttle availability for the two individual
stages. Use product lengths as in Main.
-/

section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Decoder NumberField HorizontalPacket AlgebraicTransport Real Filter
open OAI.NumberTheory.ABC.Transport (EvenFibers)

variable {d s : ℕ} [NeZero s] {K : Type} [Field K]

/-- Connectivity from individually available shuttles. -/
theorem connect [NeZero d]
    {σ : Scale} {H : Fin σ.N → ℝ} {y : Fin σ.N → Fin σ.n → 𝓞 K}
    {shape : Shape d s}
    {Minus Plus : Type} [Fintype Minus] [Fintype Plus] [Nonempty Minus] [Nonempty Plus]
    {start : Minus → G d (𝓞 K)} {hub : Plus → G d (𝓞 K)}
    {feeStart : ℕ → ℝ} {feeHub : Fin σ.N → ℕ → ℝ}
    (h₁ : Served shape σ.a start hub feeStart (exp (-σ.lam * σ.B)))
    (h₂ : ∀ i j, Served shape σ.a hub (fun x => hub x * central d (y i j))
      (feeHub i) (exp (-σ.kappa * σ.B)))
    (budget₁ : log (Fintype.card Minus) ≤ σ.B)
    (budget₂ : log (Fintype.card Plus) ≤ σ.cmask * σ.B)
    (budget : ∀ i q, feeHub i q + feeStart q ≤ σ.zeta * σ.gamma / 4 * q * H i) :
    Connected σ H y shape := by
  obtain ⟨e₀, h₁⟩ := h₁
  choose e he using fun ij : Fin σ.N × Fin σ.n => h₂ ij.1 ij.2
  refine ⟨e₀ + ∑ ij, e ij, ?_⟩
  filter_upwards [h₁, eventually_all.mpr he] with q h₁ he P hp
  obtain ⟨d₀, le₀, sh₀⟩ := h₁ P hp
  choose len le sh using fun ij => he ij P hp
  -- Synchronize on the product length.
  let D := d₀ * ∏ ij, len ij
  have hD : 0 < D := mul_pos sh₀.pos (Finset.prod_pos fun ij _ => (sh ij).pos)
  have : NeZero D := ⟨hD.ne'⟩
  have dv : d₀ ∣ Fintype.card (Fin D) := by rw [Fintype.card_fin]; exact dvd_mul_right ..
  have dl (ij) : len ij ∣ Fintype.card (Fin D) := by
    rw [Fintype.card_fin]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ ij)) _
  -- Extract transports.
  obtain ⟨minus, hm⟩ := EvenFibers.exists_of_dvd (sh₀.left.trans dv)
  obtain ⟨plus, hp⟩ := EvenFibers.exists_of_dvd (sh₀.right.trans dv)
  obtain ⟨via, hv⟩ := (sh₀.ride dv hm hp).forward
  choose leg hl using fun i j => ((sh (i, j)).ride (dl (i, j)) hp hp).forward
  refine ⟨{
    D := Fin D
    Minus, Plus, minus, plus, start, hub, via, leg
    minus_even := hm
    plus_even := hp
    minus_log := budget₁
    plus_log := budget₂
    feeStart := feeStart q
    feeHub := fun i => feeHub i q
    via_good := hv
    leg_good := hl
    cheap := fun i => budget i q }, ?_⟩
  change Fintype.card (Fin D) ≤ _
  rw [Fintype.card_fin, pow_add, ← Finset.prod_pow_eq_pow_sum]
  exact Nat.mul_le_mul le₀ (Finset.prod_le_prod' fun ij _ => le ij)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_HorizontalPacket_Curves
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeSlot _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Aperture.val_embed
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Horizontal mask curves

Changing coefficient ring, translating the parameter, and acting on
the left by a constant mask all preserve horizontality.
-/

section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

open Polynomial OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder

variable {d s : ℕ}

namespace Shape

variable (S : Shape d s)

lemma jump_simple (i : Fin d) : S.jump (Root.simple i) ≤ 1 := by
  simp only [jump, Root.simple_i, Root.simple_j]
  by_contra! h
  obtain ⟨j, hj⟩ := S.onto ⟨(S.wt i.castSucc).val + 1, by omega⟩
  have : (S.wt j).val = (S.wt i.castSucc).val + 1 := congrArg Fin.val hj
  rcases le_or_gt j i.castSucc with h₀|h₀
  · have := S.mono h₀
    omega
  · have := S.mono (show i.succ ≤ j from h₀)
    omega

end Shape

variable {R A T : Type} [CommRing R] [CommRing A] [CommRing T]
  {S : Shape d s} {g : G d (Polynomial R)} {D : ℕ}

lemma eval₂_C_matrix (h : G d R) (f : R →+* A) (x : A) :
    Unitriangular.map (eval₂RingHom f x) (Unitriangular.map C h) = Unitriangular.map f h :=
  entry_ext fun _ => by simp

lemma eval_C_matrix (h : G d R) (x : R) :
    Unitriangular.map (evalRingHom x) (Unitriangular.map C h) = h :=
  eval₂_C_matrix h (RingHom.id _) x

lemma Horizontal.left (hg : Horizontal S g D) (h : G d R) :
    Horizontal S (Unitriangular.map C h * g) D where
  pos := hg.pos
  deg r := by
    rw [entry_mul]
    refine natDegree_add_le_of_degree_le ?_ ?_
    · exact natDegree_add_le_of_degree_le (by simp) (hg.deg _)
    · exact natDegree_sum_le_of_forall_le _ _ fun _ _ =>
        (natDegree_C_mul_le ..).trans (hg.deg _)
  dvd f x z r := by
    rw [map_mul, map_mul, eval₂_C_matrix, eval₂_C_matrix, mul_inv_rev,
      mul_assoc, inv_mul_cancel_left]
    exact hg.dvd _ _ _ _

lemma horizontal_simple (S : Shape d s) (i : Fin d) :
    Horizontal S (simple i (X : Polynomial R)) 1 where
  pos := Nat.one_pos
  deg r := by rw [entry_simple]; split; exact natDegree_X_le; simp
  dvd f x z r := by
    rw [map_simple, map_simple]
    simp only [coe_eval₂RingHom, eval₂_X]
    rw [simple_add, inv_mul_cancel_left, entry_simple]
    split
    · subst r
      simpa using (pow_dvd_pow z (S.jump_simple i))
    · exact dvd_zero _

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_HorizontalPacket_Lines
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeSlot _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.NumberTheory.ABC.Witt.W.algHom_map_C _root_.OAI.NumberTheory.ABC.Witt.W.base_map _root_.OAI.NumberTheory.ABC.Witt.W.base_teich _root_.OAI.NumberTheory.ABC.Witt.W.map_id _root_.OAI.NumberTheory.ABC.Witt.W.map_teich _root_.OAI.NumberTheory.ABC.Witt.W.single_zero _root_.OAI.NumberTheory.ABC.Witt.W.slot_single _root_.OAI.NumberTheory.ABC.Witt.WDeg.zero _root_.OAI.NumberTheory.ABC.Witt.WHomog.zero _root_.OAI.NumberTheory.ABC.Witt.WLow.zero _root_.OAI.NumberTheory.ABC.Witt.base_wx _root_.OAI.NumberTheory.ABC.Witt.constantCoeff_shift _root_.OAI.NumberTheory.ABC.Witt.expandW_C _root_.OAI.NumberTheory.ABC.Witt.expandW_X _root_.OAI.NumberTheory.ABC.Witt.map_map_map_C _root_.OAI.NumberTheory.ABC.Witt.map_map_wx _root_.OAI.NumberTheory.ABC.Witt.map_shift_wx _root_.OAI.NumberTheory.ABC.Witt.map_waeval_wx _root_.OAI.NumberTheory.ABC.Witt.shift_C _root_.OAI.NumberTheory.ABC.Witt.shift_zero _root_.OAI.NumberTheory.ABC.Witt.slot_wx _root_.OAI.NumberTheory.ABC.Witt.waeval_C _root_.OAI.NumberTheory.ABC.Witt.waeval_X _root_.OAI.NumberTheory.ABC.Witt.waeval_zero _root_.OAI.NumberTheory.ABC.Witt.waeval_zero' _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Aperture.val_embed
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Restricting to elementary lines

Allows applying prior integral box expansion.
-/

section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

open Polynomial OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Witt

/-- Strong horizontal packets in particular meet
`ABC.Decoder.PacketSys.Strong` on integral masks. -/
theorem Families.Strong.onInt {d s : ℕ} [NeZero s] {S : Shape d s}
    {P : Families d s} {a : ℝ} {q : ℕ} (h : P.Strong S a q) :
    P.onInt.Strong a q := by
  intro p _
  refine ⟨(h p).dim, (h p).pop, ?_⟩
  intro σ hσ hσ' hq
  obtain ⟨B, hsub, hsize, hw⟩ := (h p).curve σ hσ hσ' hq
  let f := Unitriangular.map (Int.castRingHom (W p s (ZMod p))) (n := d+1)
  refine ⟨fun g => B (f g), fun g => hsub _, fun g => hsize _, fun g i t b => ?_⟩
  obtain ⟨w, wd, we, ws⟩ := hw _ _ ((horizontal_simple S i).left (f g)) (t : W p s (ZMod p)) b
  have eval_line (x : ℤ) :
      Unitriangular.map (evalRingHom (x : W p s (ZMod p))) (Unitriangular.map C (f g) * simple i X) =
        f (g * simple i x) := by simp [eval_C_matrix, f]
  exact ⟨w, by simpa only [one_mul] using! wd,
    by simpa only [map_intCast, eval_line] using! we,
    fun x h' hh => by simpa only [map_intCast, eval_line] using! ws x h' hh⟩

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_FiniteObstruction_EncodedShifts
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeSlot _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Aperture.val_embed
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reachability for encoded shifts

We fix the matrix size and block shape given by central transport, and
for all sufficiently large master scales S use a `Pair` of explicit
mask scales. We serve the first stage by WJ box expansion; this is
possible since we use full unitriangular groups just like WJ. The
second stage is served by central transport when the shifts to be
transported are encoded. It's crucial that the coefficient C from
central transport is fixed before the digit parameter.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Decoder NumberField HorizontalPacket Filter Real
open Central (box)
open OAI.NumberTheory.ABC.Transport (boxTheorems)

variable {s r : ℕ} [NeZero s]

private theorem fee_budget (z : ℝ) (hz : 0 < z) {X Y C : ℝ} (hY : 0 ≤ Y) :
    ∀ᶠ k : ℕ in atTop, ∀ q : ℕ, ∀ H : ℝ, 1 ≤ H / k →
      q * C * (3 * (H / k) + H / k) + q * Y * exp X ≤ z * q * H := by
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((4 * C + Y * exp X) / z))] with k hk ratio q H h
  have hk' : (k : ℝ) ≠ 0 := by positivity
  calc
    _ ≤ q * C * (3 * (H / k) + H / k) + q * Y * exp X * (H / k) := by
      gcongr 1
      exact le_mul_of_one_le_right (by positivity) h
    _ = q * (4 * C + Y * exp X) * (H / k) := by ring
    _ ≤ q * (k * z) * (H / k) := by
      gcongr
      exact (div_le_iff₀ hz).mp ratio
    _ = z * q * H := by field_simp

private theorem expand {σ : Scale} {d : ℕ} (hd : 10 ^ 6 ≤ d)
    (shape : Shape d s) {X Y : ℝ} (p : Pair d σ.S X Y)
    (K : Type) [Field K] [NumberField K] :
    Served shape σ.a (box (𝓞 K) d X) (box _ d Y)
      (fun q => q * Y * exp X) (exp (-σ.lam * σ.B)) := by
  obtain ⟨j, grid⟩ := p.grid
  obtain ⟨e, go⟩ := Transport.Expansion.proved hd σ.a_pos σ.a_le p.d_le σ.inv_a.le
    p.thresholdX j grid
  refine ⟨e, ?_⟩
  filter_upwards [go] with q hq P hp
  obtain ⟨D, le, sh⟩ := hq P.onInt hp.onInt
  exact ⟨D, le, (AlgebraicTransport.Shuttle.of_int K (𝓞 K) sh).mono le_rfl p.leakageX⟩

/-- Encoded shifts of cost ≤ H/k (and additive size input 3H/k) are
reachable when k is large enough (s,r fixed and S sufficiently large). -/
theorem reach (shift : Central.ShiftBound) (hs : 10 ^ 6 ≤ s) (hr : 0 < r) :
    ∃ d : ℕ, ∃ shape : Shape d s, ∃ _ : NeZero d,
      ∀ᶠ S : ℝ in atTop, ∀ᶠ k : ℕ in atTop,
        ∀ σ : Scale, σ.S = S → d ≤ σ.S ∧
          ∀ (K : Type) [Field K] [NumberField K]
            (H : Fin σ.N → ℝ) (y : Fin σ.N → Fin σ.n → 𝓞 K),
            (∀ i, 1 ≤ H i / k) →
            (∀ i j, Encoding.Encoded s r (y i j) (3 * (H i / k)) (H i / k)) →
            Connected σ H y shape := by
  obtain ⟨d, hd, shape, translate⟩ := shift s r hs hr
  have : NeZero d := ⟨by omega⟩
  have hd' : 1000 ≤ d := by omega
  refine ⟨d, shape, inferInstance, ?_⟩
  filter_upwards [eventually_ge_atTop (10 ^ 10), eventually_ge_atTop (64 * d : ℝ)]
    with S hS plenty
  -- The channel count isn't chosen yet; the settings here only use S.
  let σ₀ : Scale := ⟨S, hS, 1, le_rfl⟩
  obtain ⟨X, Y, p⟩ := exists_pair (NeZero.pos d) plenty
  obtain ⟨C, _, shift⟩ := translate σ₀.a_pos σ₀.a_le p.d_le σ₀.inv_a.le p.thresholdY
  filter_upwards [fee_budget (X := X) (C := C) (σ₀.zeta * σ₀.gamma / 4)
    (div_pos (mul_pos σ₀.zeta_pos σ₀.gamma_pos) (by norm_num)) p.Y_nonneg] with k hk
  intro σ hσ
  subst S
  refine ⟨p.inScale, ?_⟩
  intro K _ _ H y hH hy
  apply connect (feeHub := fun i q => q * C * (3 * (H i / k) + H i / k))
    (expand (hs.trans hd) shape p K)
  · intro i j
    obtain ⟨e, he⟩ := shift (mul_nonneg (by norm_num) (zero_le_one.trans (hH i))) (hH i) (hy i j)
    refine ⟨e, ?_⟩
    filter_upwards [he] with q hq P hp
    obtain ⟨D, le, sh⟩ := hq P hp
    exact ⟨D, le, sh.mono le_rfl p.leakageY⟩
  · exact (boxTheorems.log_card hd' (p.cardThreshold.trans p.thresholdX)).trans p.budgetX
  · exact (boxTheorems.log_card hd' (p.cardThreshold.trans p.thresholdY)).trans p.budgetY
  · exact fun i q => hk q _ (hH i)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_FiniteObstruction_ErrorBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Network: splitting the error

The discrepancy composition law separates two rank estimates.
Errors propagated from the shared first transport have low rank even
stacking vertically over labels. Errors from the second transports have
the much sharper rank estimate, one label at a time.
-/

section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Cost NumberField HorizontalPacket AlgebraicTransport Filter
open OAI.LinearAlgebra
open OAI.NumberTheory.ABC.Transport (discrepancy discrepancy_mul)
open OAI.NumberTheory.Transcendence.MatrixApprox (LowRank)
open scoped Kronecker

/-- Split the discrepancy of composed transport maps in the residue field. -/
theorem split_of_leaks {ι I G' : Type} [Fintype ι] {p n : ℕ} [Fact p.Prime]
    {lam κ B : ℝ} {P : Packet G' p}
    {x y : ι → G'} {z : I → Fin n → ι → G'}
    {R : Matrix ι ι (ZMod p)} {S : I → Fin n → Matrix ι ι (ZMod p)}
    (h : _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Leaks P x y R (Real.exp (-lam * B)))
    (k : ∀ i j, _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Leaks P y (z i j) (S i j) (Real.exp (-κ * B))) :
    HasSplit lam κ B (fun i j => discrepancy (P.F ∘ x) (P.F ∘ z i j) (S i j * R)) := by
  intro j
  let δ := discrepancy (P.F ∘ x) (P.F ∘ y) R
  let δ' (i : I) := discrepancy (P.F ∘ y) (P.F ∘ z i j) (S i j)
  let L (i : I) := S i j ⊗ₖ (1 : Matrix P.V P.V (ZMod p))
  refine ⟨(fun i => L i * δ),
    (fun i => δ' i * (R ⊗ₖ (1 : Matrix P.B P.B (ZMod p)))),
    fun i => discrepancy_mul _ (P.F ∘ y) _ _ _, ?_, ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul, ← mul_assoc]
    change LowRank _ (vcat L * δ)
    exact LowRank.mul_left h _
  · intro i
    rw [Fintype.card_prod, Nat.cast_mul, ← mul_assoc]
    exact LowRank.mul_right (k i j) _

variable {d s q : ℕ} [NeZero d] [NeZero s] {K : Type} [Field K] {σ : Scale}
    {H : Fin σ.N → ℝ} {y : Fin σ.N → Fin σ.n → 𝓞 K} {P : Families d s}

/-- Splitting the discrepancy at all sufficiently large primes.
Use first-slot reduction for transport entries and full reduction for masks. -/
theorem Network.split (net : Network σ H y P q) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (red : 𝓞 K →+* W p s (ZMod p)),
      HasSplit σ.lam σ.kappa σ.B
        (fun i j => discrepancy
          ((P p).F ∘ (fun x => Unitriangular.map red (net.start (net.minus x))))
          ((P p).F ∘ (fun x => Unitriangular.map red (net.hub (net.plus x) * central d (y i j))))
          ((net.leg i j * net.via).map (W.base.comp red))) := by
  filter_upwards [net.via_good.eventually_leaks, eventually_all.mpr fun i =>
    eventually_all.mpr fun j => (net.leg_good i j).eventually_leaks] with p hv hl
  intro inst red
  have h := hv red
  have k := fun i j => hl i j red
  simp only [Matrix.map_mul]
  exact split_of_leaks h k

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_FiniteObstruction_MatchedScales
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeSlot _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Aperture.val_embed _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Shape.jump_top
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The decoder at matching scales

WJ calculations extended to arbitrary reductions and masks. In particular
we use the earlier polarization with the new packet decoder. `s` (Witt
length) still controls polarization; `d` (flattened rank) now enters the
other size estimates.
-/

section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction

open HorizontalPacket NumberField OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.ABC.Witt Real Filter OAI.LinearAlgebra
open OAI.NumberTheory.ABC.Assembly (Fits)

variable {σ : Scale} {d T q : ℕ}

private theorem degree (f : Fits σ T q) :
    σ.Cstar * T ≤ σ.n * (q : ℝ) / 10000 := by
  have hS := σ.S_pos
  have h : σ.Cstar * (2 * σ.gamma) ≤ 1 / 10000 := by
    unfold Scale.Cstar Scale.gamma
    field_simp
    linarith [σ.hS]
  calc
    _ ≤ σ.Cstar * (2 * σ.gamma * σ.n * q) :=
      mul_le_mul_of_nonneg_left f.hi σ.Cstar_pos.le
    _ = σ.Cstar * (2 * σ.gamma) * (σ.n * (q : ℝ)) := by ring
    _ ≤ (1 / 10000) * (σ.n * (q : ℝ)) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

private theorem radius (hd : d ≤ σ.S) (f : Fits σ T q) :
    (σ.a + σ.beta * (4 * (d : ℝ)^2)) * σ.n * q ≤ σ.rho * T := by
  have hS := σ.S_pos
  have h₁ : σ.a + σ.beta * (4 * (d : ℝ)^2) ≤
      σ.a + σ.beta * (4 * σ.S^2) := by
    have := σ.beta_pos
    gcongr
  have h₂ : σ.a + σ.beta * (4 * σ.S^2) ≤ σ.rho * σ.gamma := by
    unfold Scale.a Scale.beta Scale.rho Scale.gamma
    field_simp
    nlinarith [σ.hS]
  calc
    _ ≤ σ.rho * σ.gamma * σ.n * q := by
      gcongr
      exact h₁.trans h₂
    _ = σ.rho * (σ.gamma * σ.n * q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left f.lo σ.rho_pos.le

variable {s : ℕ} [NeZero s] {S : Shape d s}

theorem packet_aspect {p : ℕ} [Fact p.Prime] [NeZero d] {P : Packet (Reduct d s p) p}
    (hd : d ≤ σ.S) (strong : Supports S P σ.a q) :
    log (Fintype.card P.V) ≤ σ.S^5 + log (Fintype.card P.B) := by
  have hV : 0 < (Fintype.card P.V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hB : 0 < (Fintype.card P.B : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hS := σ.S_pos
  have ha := σ.a_pos
  have hs : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have bound : log (8 * (d : ℝ)^2 / σ.a) ≤ σ.S^2 := by
    calc
      _ ≤ log (σ.S^10) := by
        apply log_le_log (by positivity)
        rw [div_eq_mul_one_div, σ.inv_a]
        calc
          _ ≤ 8 * σ.S^2 * σ.S^7 := by gcongr
          _ = 8 * σ.S^9 := by ring
          _ ≤ _ := σ.mul_power_le (by norm_num) (by decide)
      _ = 10 * log σ.S := by rw [log_pow]; norm_num
      _ ≤ 10 * σ.S^1 := by rw [pow_one]; linarith [log_le_sub_one_of_pos hS]
      _ ≤ _ := σ.mul_power_le (by norm_num) (by decide)
  apply le_trans (log_le_log hV strong.dim)
  rw [log_mul (by positivity) hB.ne', log_pow, Nat.cast_pow]
  gcongr
  calc
    _ ≤ (d : ℝ)^3 * σ.S^2 := by
      exact mul_le_mul_of_nonneg_left bound (by positivity)
    _ ≤ σ.S^3 * σ.S^2 := by gcongr
    _ = _ := by ring

theorem packet_size {P : Families d s} (strong : P.Strong S σ.a q) :
    ∃ e : ℕ, ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Fintype.card (P p).V ≤ p^e := by
  use (d + 1) * d^3
  filter_upwards [eventually_ge_atTop (4 * d^2 * q + 1)] with p hp
  intro inst
  apply (strong p).pop.trans
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  rw [pow_succ' p d]
  calc
    _ ≤ (4 * d^2 * q + 1) * p^d := by
      rw [add_mul, one_mul]
      gcongr
      exact one_le_pow₀ (by omega)
    _ ≤ _ := Nat.mul_le_mul_right _ hp

theorem masked_decode [NeZero d] {Axis K M : Type} [Fintype Axis] [Field K] [NumberField K]
    {A : Fin σ.n → Axis → ℤ} {z : Fin σ.N → Axis → 𝓞 K}
    {y : Fin σ.N → Fin σ.n → 𝓞 K} {P : Families d s}
    (mom : Polar.Moments A) (expr : ∀ i j, y i j = ∑ x, (A j x : 𝓞 K) * z i x)
    (hd : d ≤ σ.S) (f : Fits σ T q)
    (robust : ∀ (p : ℕ) [Fact p.Prime], Robust (P p) σ.a q)
    (mask : M → G d (𝓞 K)) (probes : ProbeData K σ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (red : 𝓞 K →+* W p s (ZMod p)),
      Certified σ s z T probes red →
      HasDecode σ.beta (fun i l => (probes.probe i l).map (W.base.comp red)) probes.first
        (P p).π (fun i j m => (P p).F (Unitriangular.map red (mask m * central d (y i j)))) := by
  filter_upwards [Polar.polar mom (NeZero.pos s) f.two_le_q] with p hp
  intro inst red cert
  simp_rw [map_mul, map_central, expr, map_sum, map_mul, map_intCast]
  intro target m
  obtain ⟨pol⟩ := @hp inst
  rw [Fintype.card_fin] at pol
  exact robust p pol cert (by positivity) (by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (degree f) (by positivity))
    σ.beta_pos.le
    (mul_le_mul_of_nonneg_right (radius hd f) (by positivity))
    target (fun j => Unitriangular.map red (mask (m j)))

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_FiniteObstruction_Incompatibility
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeSlot _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Clash

Given signs and assuming connectivity for the signed shifts,
`GivesProbes` would violate tensor price. We build the
characteristic-zero data thanks to the estimated cost for composed
transport. Then we get decodability as the aspects, split and decoding
can be obtained at any sufficiently large prime supplied with
certificates.

This clashes with `NoTransport` as soon as we're tall enough.
To arrange this, we take `T` large enough that it's possible to select
a sufficiently large compatible `q` and also that probe heights beat
dimensions.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Witt NumberField
open HorizontalPacket Filter Real OAI.LinearAlgebra
open OAI.NumberTheory.ABC.Assembly (Fits)

variable {σ : Scale} {K : Type} [Field K] [NumberField K]

section Height

open Asymptotics

private theorem eventual_bound (h₀ : ℝ) (u v : ℕ) :
    ∀ᶠ T : ℕ in atTop,
      |h₀| * (1 + u * log T + u * log T + v * log T) ≤ T := by
  have a := isLittleO_log_id_atTop.const_mul_left (u : ℝ)
  have b := isLittleO_log_id_atTop.const_mul_left (v : ℝ)
  have c := isLittleO_const_id_atTop (1 : ℝ)
  have h := ((((c.add a).add a).add b).const_mul_left |h₀|).bound zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with T hT
  exact le_trans (le_abs_self _) (by simpa using hT)

private theorem log_bound {m T e : ℕ} (hm : 0 < m) (h : m ≤ T ^ e) :
    log m ≤ e * log T := by
  rw [← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast h)

private theorem tall (h₀ : ℝ) (u v : ℕ) :
    ∀ᶠ T : ℕ in atTop, ∀ d : TransportPrice.Data K σ,
      Fintype.card d.Row ≤ T ^ u → Fintype.card d.Col ≤ T ^ u →
      Fintype.card d.D ≤ T ^ v → (∀ i, T ≤ d.h i) →
      d.Tall h₀ := by
  filter_upwards [eventual_bound h₀ u v] with T hT
  intro d hr hc hD hh i
  apply le_trans _ (hT.trans (hh i))
  have hr₀ : 0 ≤ log (Fintype.card d.Row) := log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hc₀ : 0 ≤ log (Fintype.card d.Col) := log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hD₀ : 0 ≤ log (Fintype.card d.D) := log_nonneg (by exact_mod_cast Fintype.card_pos)
  gcongr
  · exact le_abs_self _
  · exact log_bound Fintype.card_pos hr
  · exact log_bound Fintype.card_pos hc
  · exact log_bound Fintype.card_pos hD

end Height

variable {s d : ℕ} [NeZero s] [NeZero d] {Axis : Type} [Fintype Axis]
  {H : Fin σ.N → ℝ} {y : Fin σ.N → Fin σ.n → 𝓞 K}
  {A : Fin σ.n → Axis → ℤ} {z : Fin σ.N → Axis → 𝓞 K}
  {shape : Shape d s}

section

variable {T q : ℕ} {P : Families d s}
  (net : Network σ H y P q) (fit : Fits σ T q)
  (probes : ProbeData K σ) (scaled : ∀ i, probes.h i = T * H i) (hH : ∀ i, 1 ≤ H i)

private theorem decodable
    (hd : d ≤ σ.S)
    (mom : Polar.Moments A) (expr : ∀ i j, y i j = ∑ x, (A j x : 𝓞 K) * z i x)
    (strong : P.Strong shape σ.a q)
    (robust : ∀ (p : ℕ) [Fact p.Prime], Robust (P p) σ.a q)
    (certs : ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (red : 𝓞 K →+* W p s (ZMod p)),
      Certified σ s z T probes red) :
    (build net fit probes scaled hH).Decodable := by
  obtain ⟨e, size⟩ := packet_size strong
  have decode := masked_decode mom expr hd fit robust net.hub probes
  refine ⟨e, (certs.and_eventually (size.and (decode.and net.split))).mono ?_⟩
  rintro p ⟨⟨inst, red, cert⟩, sz, dec, split⟩
  let witness : (build net fit probes scaled hH).Residue p := {
    red := W.base.comp red
    V := (P p).V
    B := (P p).B
    aspect := packet_aspect hd (strong p)
    «π» := (P p).π
    Fminus := fun m => (P p).F (Unitriangular.map red (net.start m))
    Fplus := fun i j m => (P p).F (Unitriangular.map red (net.hub m * central d (y i j)))
    proj_minus := fun _ => (P p).left_inv _
    proj_plus := fun _ _ _ => (P p).left_inv _
    split := split red
    decode := dec red cert }
  exact ⟨inst, witness, sz⟩

end

/-- The no-transport theorem precludes probes given polynomial-size
networks for the signed shifts. -/
theorem clash (price : TransportPrice.NoTransport) (pack : HorizontalPacket.RobustPacketExistence)
    (hs : 2 ≤ s) (hd : d ≤ σ.S) (hH : ∀ i, 1 ≤ H i)
    (mom : Polar.Moments A) (expr : ∀ i j, y i j = ∑ x, (A j x : 𝓞 K) * z i x)
    (conn : Connected σ H y shape) :
    ¬ GivesProbes σ s z H := by
  obtain ⟨h₀, price⟩ := price σ
  obtain ⟨e, nets⟩ := conn
  have packets := pack shape hs σ.a σ.a_pos σ.a_le
  have joint := Assembly.eventually_fit σ (packets.and nets)
  rintro ⟨u, probes⟩
  obtain ⟨T, ⟨d', hd', hr, hc, certs⟩, ⟨q, fit, ⟨P, strong, robust⟩, make⟩, high⟩ :=
    (probes.and_eventually (joint.and (tall (K := K) (σ := σ) h₀ u (2 * e)))).exists
  obtain ⟨net, sz⟩ := make P strong
  refine price K _ ?_ (decodable net fit d' hd' hH hd mom expr strong robust certs)
  refine high _ hr hc ?_ ?_
  · rw [pow_mul]
    exact sz.trans (Nat.pow_le_pow_left fit.q_le e)
  · intro i
    change (T : ℝ) ≤ d'.h i
    rw [hd']
    exact le_mul_of_one_le_right (by positivity) (hH i)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_FiniteObstruction_Extension
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Extension of an encoding

The obstruction uses varying fields of origin for grid shifts. Transfer an
encoding to the joint ambient number field in which probing and transport
are performed.
-/

section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction

open NumberField MvPolynomial Encoding
open scoped nonZeroDivisors

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

private theorem extend (f : 𝓞 L →+* 𝓞 K) :
    ∃ g : L →+* K, ∀ x : 𝓞 L, g x = f x := by
  let h := (algebraMap (𝓞 K) K).comp f
  have hh : ∀ x : Algebra.algebraMapSubmonoid (𝓞 L) ℤ⁰, IsUnit (h x) := by
    rintro ⟨x, hx⟩
    change IsUnit (h x)
    obtain ⟨n, hn, rfl⟩ := hx
    rw [eq_intCast, map_intCast]
    exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hn))
  exact ⟨IsLocalization.lift hh, IsLocalization.lift_eq hh⟩

/-- Extend field preserving an encoding at the original cost. -/
theorem encoded_map {s r : ℕ} {y : 𝓞 L} {J B : ℝ} (hy : Encoded s r y J B)
    (f : 𝓞 L →+* 𝓞 K) : Encoded s r (f y) J B := by
  obtain ⟨g, hg⟩ := extend f
  obtain ⟨D, hs, H, hl, hu, p, hd, hn, a, ha, hj⟩ := hy
  refine ⟨D, hs, H, hl, hu, p, hd, hn, fun i => g (a i), ?_, ?_⟩
  · intro i
    obtain ⟨b, c, hc, e, arch⟩ := ha i
    refine ⟨f b, f c, ?_, ?_, ?_⟩
    · have h : (c : L) ≠ 0 := fun he => hc (Subtype.ext he)
      have hf : (f c : K) ≠ 0 := by rw [← hg]; exact (map_ne_zero g).mpr h
      exact fun he => hf (by rw [he]; rfl)
    · rw [← hg, ← hg, ← map_mul, e]
    · intro v
      let w := InfinitePlace.mk (v.embedding.comp g)
      rw [← hg, ← hg, ← v.norm_embedding_eq, ← v.norm_embedding_eq]
      exact arch w
  · intro α hα
    rw [Subsingleton.elim (Int.castRingHom K) (g.comp (Int.castRingHom L)),
      ← hg, ← map_eval₂Hom, hj α hα]
    split <;> simp

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_RamificationMean
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open OAI.NumberTheory.Transcendence.Arith NumberField OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

namespace OAI.NumberTheory.Vojta.Unbounded

section
variable (F : Type) [Field F] [NumberField F]

-- compare Vojta.logDiscr_nonneg
lemma logRD_nonneg : 0 ≤ normalizedLogDiscriminant F :=
  div_nonneg (Real.log_nonneg
    (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))) (by positivity)

lemma one_le_cost {u : ℝ} (hu : 0 ≤ u) : 1 ≤ cost u F :=
  one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).succ_le) hu)
    (le_add_of_nonneg_right (logRD_nonneg F))

end

end OAI.NumberTheory.Vojta.Unbounded
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_FiniteObstruction_SignedSums
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Encoding signed combinations

We arrange `r` before the digit parameter, then take the input heights
sufficiently large relative to field costs.
-/

section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction

open Encoding Real NumberField

private theorem signed_house {L Axis : Type} [Field L] [NumberField L] [Fintype Axis]
    {B : ℝ} {z : Axis → 𝓞 L} {α : Axis → ℤ}
    (hc : Fintype.card Axis ≤ B) (ha : ∀ x, |α x| = 1)
    (hz : ∀ x (v : InfinitePlace L), v (z x : L) ≤ exp (2 * B)) (v : InfinitePlace L) :
    v (((∑ x, (α x : 𝓞 L) * z x : 𝓞 L) : L)) ≤ exp (3 * B) := by
  rw [← v.norm_embedding_eq]
  change ‖(v.embedding.comp (algebraMap (𝓞 L) L)) _‖ ≤ _
  rw [map_sum]
  calc
    _ ≤ ∑ _x : Axis, exp (2 * B) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [map_mul, map_intCast, norm_mul, Complex.norm_intCast, ← Int.cast_abs, ha,
        Int.cast_one, one_mul]
      exact (v.norm_embedding_eq _).le.trans (hz x v)
    _ = (Fintype.card Axis : ℝ) * exp (2 * B) := by simp
    _ ≤ exp B * exp (2 * B) :=
      mul_le_mul_of_nonneg_right (hc.trans (by linarith [add_one_le_exp B])) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

private theorem bump {L : Type} [Field L] [NumberField L]
    {s r : ℕ} {y : 𝓞 L} {J A B : ℝ} (e : Encoded s r y J A) (h : A ≤ B) :
    Encoded s r y J B := by
  obtain ⟨D, hs, H, hl, hu, p, hd, hn, rest⟩ := e
  exact ⟨D, hs, H, hl, hu.trans h, p, hd, hn.trans (by gcongr), rest⟩

theorem light (h : Encoding.ConstantJetBound) {s : ℕ} (hs : 2 ≤ s) {u : ℝ} (hu : 0 < u) :
    ∃ r : ℕ, 0 < r ∧
    ∀ (k : ℝ), 0 < k → ∀ (Axis : Type) [Fintype Axis] [Nonempty Axis],
      ∃ C : ℝ, ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
        (f : 𝓞 L →+* 𝓞 K) (y : Axis → 𝓞 L) (z : Axis → 𝓞 K) (H : ℝ),
        (∀ x, f (y x) = z x) →
        (∀ x (v : InfinitePlace L), v (y x : L) ≤ exp (2 * H / k)) →
        C * cost u L ≤ H →
        1 ≤ H / k ∧
          ∀ α : Axis → ℤ, (∀ x, |α x| = 1) →
            Encoded s r (∑ x, (α x : 𝓞 K) * z x) (3 * (H / k)) (H / k) := by
  obtain ⟨r, hr, A, hA, encode⟩ := h s hs u hu
  refine ⟨r, hr, ?_⟩
  intro k hk Axis _ _
  let n : ℝ := Fintype.card Axis
  have hn : 1 ≤ n := by dsimp [n]; exact_mod_cast Fintype.card_pos (α := Axis)
  refine ⟨(A + n) * k, ?_⟩
  intro K L _ _ _ _ f y z H e house hh
  have cost₁ : 1 ≤ cost u L := one_le_cost L hu.le
  have hb : (A + n) * cost u L ≤ H / k := by
    rwa [le_div_iff₀ hk, mul_right_comm]
  have ha : A * cost u L ≤ H / k :=
    le_trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by linarith)) (by positivity)) hb
  have hc : n ≤ H / k :=
    (show n ≤ A + n by linarith).trans
      ((le_mul_of_one_le_right (by positivity) cost₁).trans hb)
  refine ⟨hn.trans hc, ?_⟩
  intro α hα
  simp_rw [← e, ← map_intCast f, ← map_mul, ← map_sum]
  apply encoded_map
  apply bump _ ha
  exact encode L _ _ (by linarith)
    (signed_house hc hα (by rwa [← mul_div_assoc]))

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_FiniteObstruction_Exclusion
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeSlot _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Combining to prove the finite obstruction

Use encoding and reachability to feed the clash lemma.
We choose the polarization width after fixing degree, radius and
saving factors (through S), after k and after the axes.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction

open OAI.NumberTheory.ABC NumberField Filter

private theorem signs {S : ℝ} (hS : 10 ^ 10 ≤ S) (Axis : Type) [Fintype Axis] (n₀ : ℕ) :
    ∃ σ : Scale, σ.S = S ∧ n₀ ≤ σ.n ∧
      ∃ A : Fin σ.n → Axis → ℤ, (∀ i x, |A i x| = 1) ∧ Polar.Moments A := by
  let Q := 2 ^ (1 + Fintype.card Axis + n₀)
  have hQ : 1 + Fintype.card Axis + n₀ < Q := Nat.lt_two_pow_self
  have : Q ≤ Q ^ 2 := Nat.le_self_pow (by decide) _
  refine ⟨⟨S, hS, Q ^ 2, by omega⟩, rfl, show n₀ ≤ Q ^ 2 by omega, ?_⟩
  exact Polar.signs Q (by omega) ⟨_, rfl⟩ Axis _ (by omega) (dvd_refl _)

theorem combine_s845_oai (enc : Encoding.ConstantJetBound) (shift : Central.ShiftBound)
    (decks : HorizontalPacket.RobustPacketExistence) (price : TransportPrice.NoTransport) :
    ListObstruction := by
  intro s _ hs u hu
  have hs' : 2 ≤ s := by omega
  obtain ⟨r, hr, boot⟩ := light enc hs' hu
  obtain ⟨d, shape, inst, reach⟩ := reach shift hs hr
  filter_upwards [eventually_ge_atTop (10 ^ 10), reach] with S hS reach
  filter_upwards [eventually_ge_atTop 1, reach] with k hk reach
  intro Axis _ _ _ n₀
  obtain ⟨σ, hσ, hn, A, hA, mom⟩ := signs hS Axis n₀
  obtain ⟨hd, connect⟩ := reach σ hσ
  have hk' : 0 < (k : ℝ) := by positivity
  obtain ⟨C, boot⟩ := boot k hk' Axis
  refine ⟨σ, hσ, hn, C, ?_⟩
  intro K _ _ z H _ lifts
  let y (i : Fin σ.N) (j : Fin σ.n) := ∑ x, (A j x : 𝓞 K) * z i x
  have hh (i) : 1 ≤ H i / k ∧
      ∀ j, Encoding.Encoded s r (y i j) (3 * (H i / k)) (H i / k) := by
    obtain ⟨L, _, _, f, t, e, small, high⟩ := lifts i
    obtain ⟨h, sum⟩ := boot K L f t _ _ e small high
    exact ⟨h, fun j => sum _ (hA j)⟩
  have hH (i) : 1 ≤ H i :=
    le_trans (by exact_mod_cast hk) ((one_le_div hk').mp (hh i).1)
  exact clash price decks hs' hd hH mom (fun _ _ => rfl)
    (connect K H y (fun i => (hh i).1) (fun i => (hh i).2))

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
end

theorem solution : type_of% @OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.combine_s845_oai := @OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.combine_s845_oai
