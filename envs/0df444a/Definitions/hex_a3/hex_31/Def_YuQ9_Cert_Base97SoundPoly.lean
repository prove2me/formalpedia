-- Prove2me | Definitions.hex_a3.hex_31.Def_YuQ9_Cert_Base97SoundPoly
-- name    : YuQ9_Cert_Base97SoundPoly
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T12:07:30.775774+00:00
-- url     : https://prove2.me/theorems/a331a727-77ea-5f34-ac49-3ef20fe037d2
-- title:
--   YuQ9.Cert.Base97SoundPoly: verbatim lift of upstream YuQ9/Cert/Base97SoundPoly.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Cert/Base97SoundPoly.lean (0 bytes) into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and Mathlib module imports are kept as they are; the body is otherwise byte-identical to upstream: 55 public constants, 35 private. Absolute-value bars are left exactly as upstream wrote them, because no module in this card's import closure defines its own abs - the notation resolves to Mathlib's abs on a linear ordered additive commutative group, as it does upstream. Verified against the 1947-card live universe: zero constant-vs-constant collisions. Part of the YuQ9/Headline downstream lane.

import Definitions.hex_7b.hex_c5.Def_YuQ9_Base97_BernsteinUr
import Definitions.hex_72.hex_37.Def_YuQ9_Cert_Base97Eval
import Definitions.hex_e4.hex_c9.Def_YuQ9_Cert_Base97SoundExcl
import Definitions.hex_01.hex_72.Def_YuQ9_Cert_Base97SoundRows
import Definitions.hex_d3.hex_ea.Def_YuQ9_Cert_Base97SoundRowsEval
import Definitions.hex_8d.hex_ee.Def_YuQ9_Cert_Base97SoundTails
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.GCD
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Zorn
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
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.WithTop

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Cert.Base97SoundPoly`: Degree-10 Polynomial, Bernstein & Row-Contribution Soundness

Proves Ball96 enclosure soundness and `.ok` propagation for:
- `B.lt`, `B.negPred`, `f9Ball`, `F9_mono_nonneg`
- `Poly10B` arithmetic (`zero`, `const`, `add`, `scale`, `addScaled`, `negF9`, `powDiff`, `prodPowDiff`)
- `affineShift10At`, `affineShift10B`, `bernFromShift10At`, `bernCoeff10B`
- `.ok` propagation (`poly10B_add_c0_ok`, `poly10B_addScaled_c0_ok`, `checkBern10Neg_p0_c0_ok`,
  `addEqContrib10B_p0_c0_ok`, `addRowContrib10B_p0_c0_ok`, `evalRowRhsPoly10_dom76`)
- `evalRowRhsPoly10_sound`
- `MomPolys10R`, `MomPolys10B.Sound`, `evalEqListReal`, `evalRowListReal`
- `addEqContrib10B_sound`, `rowPolyReal_r_indep`, `addRowContrib10B_sound`
-/

set_option autoImplicit false

namespace YuQ9.Cert.Base97Sound

open YuHalf.Cert YuQ9.Cert.Base97Eval QStab YuQ9.Base97 YuQ9.Base97.Rows YuQ9.Base97.BernsteinUr

/-! ## 1. `B.lt` / `B.negPred` `.ok` Helpers & `f9Ball` Soundness -/

private lemma B_lt_eq (a b : B) :
    B.lt a b = band (band a.ok b.ok) (Nat.blt (Nat.add a.M (Nat.add a.R b.R)) b.M) := rfl

private lemma B_negPred_eq (a : B) : B.negPred a = B.lt a B.zero := rfl

lemma B_lt_ok_left {a b : B} (h : B.lt a b = true) : a.ok = true := by
  rw [B_lt_eq] at h
  exact (band_eq_true_iff.mp (band_eq_true_iff.mp h).1).1

lemma B_lt_ok_right {a b : B} (h : B.lt a b = true) : b.ok = true := by
  rw [B_lt_eq] at h
  exact (band_eq_true_iff.mp (band_eq_true_iff.mp h).1).2

lemma B_negPred_ok {a : B} (h : B.negPred a = true) : a.ok = true := by
  rw [B_negPred_eq] at h
  exact B_lt_ok_left h

private lemma Bmem_int_c (n : ℤ) (x : ℝ) (hx : (n : ℝ) = x) : Bmem (B.ofInt n) x := by
  have h := Bmem_ofInt n; rwa [hx] at h

private lemma Bmem_rat_c (n : ℤ) (d : ℕ) (x : ℝ) (hx : (n : ℝ) / (d : ℝ) = x) : Bmem (B.ofRat n d) x := by
  have h := Bmem_ofRat n d; rwa [hx] at h

private lemma Bmem_rw {b : B} {x y : ℝ} (h : Bmem b x) (heq : x = y) : Bmem b y :=
  heq ▸ h

private lemma Bmem_chooseNat (n k : ℕ) :
    Bmem (B.ofInt (Int.ofNat (chooseNat n k))) ((Nat.choose n k : ℕ) : ℝ) :=
  Bmem_rw (Bmem_ofNat_real (chooseNat n k)) (by rw [chooseNat_eq_choose])

private lemma Bmem_chooseRat (i k : ℕ) :
    Bmem (B.ofRat (Int.ofNat (chooseNat i k)) (chooseNat 10 k))
      ((Nat.choose i k : ℝ) / (Nat.choose 10 k : ℝ)) :=
  Bmem_rw (Bmem_ofRat (Int.ofNat (chooseNat i k)) (chooseNat 10 k))
    (by simp [chooseNat_eq_choose])

private lemma nat_blt_true {a b : ℕ} (h : a < b) : Nat.blt a b = true :=
  Nat.ble_eq.mpr h

private lemma nat_blt_false {a b : ℕ} (h : ¬(a < b)) : Nat.blt a b = false := by
  cases hb : Nat.blt a b
  · rfl
  · exact absurd (Nat.ble_eq.mp hb) h

private lemma sum_fin11 (f : Fin 11 → ℝ) :
    ∑ k : Fin 11, f k =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  have h : (Finset.univ : Finset (Fin 11)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
  rw [h]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  ring

lemma Bmem_f9Ball {rB : B} {r : ℝ} (hr : Bmem rB r) : Bmem (f9Ball rB) (YuQ9.Spec.F9 r) := by
  unfold f9Ball YuQ9.Spec.F9
  rw [B.withStrict_eq]
  have hr2 := Bmem_sq hr
  have h := Bmem_mul hr2 (Bmem_add (Bmem_int_c 36 36 (by norm_num))
    (Bmem_mul hr2 (Bmem_add (Bmem_int_c 126 126 (by norm_num))
      (Bmem_mul hr2 (Bmem_add (Bmem_int_c 84 84 (by norm_num))
        (Bmem_mul (Bmem_int_c 9 9 (by norm_num)) hr2))))))
  exact Bmem_rw h (by ring)

lemma F9_mono_nonneg {r₁ r₂ : ℝ} (h0 : 0 ≤ r₁) (hle : r₁ ≤ r₂) :
    YuQ9.Spec.F9 r₁ ≤ YuQ9.Spec.F9 r₂ := by
  unfold YuQ9.Spec.F9
  have h2 : r₁ ^ 2 ≤ r₂ ^ 2 := by nlinarith
  have h4 : r₁ ^ 4 ≤ r₂ ^ 4 := by nlinarith [sq_nonneg r₁, sq_nonneg r₂]
  have h6 : r₁ ^ 6 ≤ r₂ ^ 6 := by nlinarith [sq_nonneg r₁, sq_nonneg r₂, sq_nonneg (r₁ ^ 2), sq_nonneg (r₂ ^ 2)]
  have h8 : r₁ ^ 8 ≤ r₂ ^ 8 := by nlinarith [sq_nonneg (r₁ ^ 2), sq_nonneg (r₂ ^ 2), sq_nonneg (r₁ ^ 3), sq_nonneg (r₂ ^ 3)]
  linarith

/-! ## 2. `Poly10B` Soundness & Degree-10 Bernstein Soundness -/

/-- Real coefficient vector of degree `≤ 10`. -/
abbrev Poly10R := Fin 11 → ℝ

/-- Componentwise Ball96 enclosure of a degree-`≤ 10` real polynomial. -/
def _root_.YuQ9.Cert.Base97Eval.Poly10B.Sound (p : Poly10B) (c : Poly10R) : Prop :=
  ∀ k : Fin 11, Bmem (p.get k.1) (c k)

private lemma Poly10B_sound_rw {p : Poly10B} {c₁ c₂ : Poly10R}
    (h : p.Sound c₁) (heq : ∀ k, c₁ k = c₂ k) : p.Sound c₂ :=
  fun k => heq k ▸ h k

private lemma Poly10B_sound_mk {b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : B} {c : Poly10R}
    (h0 : Bmem b0 (c 0)) (h1 : Bmem b1 (c 1)) (h2 : Bmem b2 (c 2)) (h3 : Bmem b3 (c 3))
    (h4 : Bmem b4 (c 4)) (h5 : Bmem b5 (c 5)) (h6 : Bmem b6 (c 6)) (h7 : Bmem b7 (c 7))
    (h8 : Bmem b8 (c 8)) (h9 : Bmem b9 (c 9)) (h10 : Bmem b10 (c 10)) :
    (Poly10B.mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10).Sound c := fun k => by
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10

def poly10ZeroR : Poly10R := fun _ => 0

def poly10ConstR (x : ℝ) : Poly10R := fun k => if k.1 = 0 then x else 0

def poly10AddR (c₁ c₂ : Poly10R) : Poly10R := fun k => c₁ k + c₂ k

def poly10ScaleR (s : ℝ) (c : Poly10R) : Poly10R := fun k => s * c k

def poly10NegF9R : Poly10R := fun k =>
  match k.1 with
  | 2 => -36 | 4 => -126 | 6 => -84 | 8 => -9 | _ => 0

def poly10PowDiffR (r0 : ℝ) (d : ℕ) : Poly10R := fun k =>
  if k.1 = 0 then -(r0 ^ d)
  else if k.1 = d then 1
  else 0

def poly10ProdPowDiffR (r0 : ℝ) (a b : ℕ) : Poly10R :=
  poly10AddR (poly10PowDiffR r0 a) (poly10ScaleR (-1) (poly10PowDiffR r0 (a + b)))

lemma evalPoly_poly10ZeroR (r : ℝ) : evalPoly poly10ZeroR r = 0 := by
  simp [evalPoly, poly10ZeroR]

lemma evalPoly_poly10ConstR (x r : ℝ) : evalPoly (poly10ConstR x) r = x := by
  unfold evalPoly poly10ConstR
  rw [Fin.sum_univ_succ]; simp

lemma evalPoly_poly10AddR (c₁ c₂ : Poly10R) (r : ℝ) :
    evalPoly (poly10AddR c₁ c₂) r = evalPoly c₁ r + evalPoly c₂ r := by
  unfold evalPoly poly10AddR
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma evalPoly_poly10ScaleR (s : ℝ) (c : Poly10R) (r : ℝ) :
    evalPoly (poly10ScaleR s c) r = s * evalPoly c r := by
  unfold evalPoly poly10ScaleR
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma evalPoly_poly10NegF9R (r : ℝ) : evalPoly poly10NegF9R r = -YuQ9.Spec.F9 r := by
  unfold evalPoly poly10NegF9R YuQ9.Spec.F9
  rw [sum_fin11]
  norm_num; ring

lemma evalPoly_poly10PowDiffR (r0 r : ℝ) {d : ℕ} (hd1 : 1 ≤ d) (hd10 : d ≤ 10) :
    evalPoly (poly10PowDiffR r0 d) r = r ^ d - r0 ^ d := by
  unfold evalPoly poly10PowDiffR
  interval_cases d <;> rw [sum_fin11] <;> simp <;> ring

lemma evalPoly_poly10ProdPowDiffR (r0 r : ℝ) {a b : ℕ}
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hab : a + b ≤ 10) :
    evalPoly (poly10ProdPowDiffR r0 a b) r = r ^ a * (1 - r ^ b) - r0 ^ a * (1 - r0 ^ b) := by
  unfold poly10ProdPowDiffR
  rw [evalPoly_poly10AddR, evalPoly_poly10ScaleR,
      evalPoly_poly10PowDiffR r0 r ha1 (by omega),
      evalPoly_poly10PowDiffR r0 r (by omega) hab, pow_add, pow_add]
  ring

private lemma evalPoly_powDiff_1 (r0 r : ℝ) : evalPoly (poly10PowDiffR r0 1) r = r - r0 := by
  rw [evalPoly_poly10PowDiffR r0 r (by omega) (by omega)]; ring
private lemma evalPoly_powDiff_2 (r0 r : ℝ) : evalPoly (poly10PowDiffR r0 2) r = r ^ 2 - r0 ^ 2 :=
  evalPoly_poly10PowDiffR r0 r (by omega) (by omega)
private lemma evalPoly_powDiff_3 (r0 r : ℝ) : evalPoly (poly10PowDiffR r0 3) r = r ^ 3 - r0 ^ 3 :=
  evalPoly_poly10PowDiffR r0 r (by omega) (by omega)
private lemma evalPoly_powDiff_4 (r0 r : ℝ) : evalPoly (poly10PowDiffR r0 4) r = r ^ 4 - r0 ^ 4 :=
  evalPoly_poly10PowDiffR r0 r (by omega) (by omega)
private lemma evalPoly_powDiff_5 (r0 r : ℝ) : evalPoly (poly10PowDiffR r0 5) r = r ^ 5 - r0 ^ 5 :=
  evalPoly_poly10PowDiffR r0 r (by omega) (by omega)
private lemma evalPoly_prodPowDiff_1_2 (r0 r : ℝ) :
    evalPoly (poly10ProdPowDiffR r0 1 2) r = r * (1 - r ^ 2) - r0 * (1 - r0 ^ 2) := by
  rw [evalPoly_poly10ProdPowDiffR r0 r (by omega) (by omega) (by omega)]; ring
private lemma evalPoly_prodPowDiff_2_1 (r0 r : ℝ) :
    evalPoly (poly10ProdPowDiffR r0 2 1) r = r ^ 2 * (1 - r) - r0 ^ 2 * (1 - r0) := by
  rw [evalPoly_poly10ProdPowDiffR r0 r (by omega) (by omega) (by omega)]; ring
private lemma evalPoly_prodPowDiff_2_2 (r0 r : ℝ) :
    evalPoly (poly10ProdPowDiffR r0 2 2) r = r ^ 2 * (1 - r ^ 2) - r0 ^ 2 * (1 - r0 ^ 2) :=
  evalPoly_poly10ProdPowDiffR r0 r (by omega) (by omega) (by omega)
private lemma evalPoly_prodPowDiff_3_1 (r0 r : ℝ) :
    evalPoly (poly10ProdPowDiffR r0 3 1) r = r ^ 3 * (1 - r) - r0 ^ 3 * (1 - r0) := by
  rw [evalPoly_poly10ProdPowDiffR r0 r (by omega) (by omega) (by omega)]; ring
private lemma evalPoly_prodPowDiff_3_2 (r0 r : ℝ) :
    evalPoly (poly10ProdPowDiffR r0 3 2) r = r ^ 3 * (1 - r ^ 2) - r0 ^ 3 * (1 - r0 ^ 2) :=
  evalPoly_poly10ProdPowDiffR r0 r (by omega) (by omega) (by omega)
private lemma evalPoly_prodPowDiff_5_1 (r0 r : ℝ) :
    evalPoly (poly10ProdPowDiffR r0 5 1) r = r ^ 5 * (1 - r) - r0 ^ 5 * (1 - r0) := by
  rw [evalPoly_poly10ProdPowDiffR r0 r (by omega) (by omega) (by omega)]; ring
private lemma evalPoly_prodPowDiff_7_3 (r0 r : ℝ) :
    evalPoly (poly10ProdPowDiffR r0 7 3) r = r ^ 7 * (1 - r ^ 3) - r0 ^ 7 * (1 - r0 ^ 3) :=
  evalPoly_poly10ProdPowDiffR r0 r (by omega) (by omega) (by omega)

lemma poly10B_sound_zero : Poly10B.zero.Sound poly10ZeroR := fun k => by
  fin_cases k <;> exact Bmem_zero

lemma poly10B_sound_const {xB : B} {x : ℝ} (hx : Bmem xB x) :
    (Poly10B.const xB).Sound (poly10ConstR x) :=
  Poly10B_sound_mk hx Bmem_zero Bmem_zero Bmem_zero Bmem_zero Bmem_zero
    Bmem_zero Bmem_zero Bmem_zero Bmem_zero Bmem_zero

lemma poly10B_sound_add {p q : Poly10B} {c₁ c₂ : Poly10R}
    (hp : p.Sound c₁) (hq : q.Sound c₂) :
    (Poly10B.add p q).Sound (poly10AddR c₁ c₂) := fun k => by
  have h1 := hp k; have h2 := hq k
  fin_cases k <;> exact Bmem_add h1 h2

lemma poly10B_sound_scale {sB : B} {p : Poly10B} {s : ℝ} {c : Poly10R}
    (hs : Bmem sB s) (hp : p.Sound c) :
    (Poly10B.scale sB p).Sound (poly10ScaleR s c) := fun k => by
  have h1 := hp k
  fin_cases k <;> exact Bmem_mul hs h1

lemma poly10B_sound_addScaled {p q : Poly10B} {sB : B} {c₁ c₂ : Poly10R} {s : ℝ}
    (hp : p.Sound c₁) (hs : Bmem sB s) (hq : q.Sound c₂) :
    (Poly10B.addScaled p sB q).Sound (poly10AddR c₁ (poly10ScaleR s c₂)) :=
  poly10B_sound_add hp (poly10B_sound_scale hs hq)

lemma poly10B_sound_negF9 : Poly10B.negF9.Sound poly10NegF9R :=
  Poly10B_sound_mk Bmem_zero Bmem_zero (Bmem_int_c (-36) (-36) (by norm_num))
    Bmem_zero (Bmem_int_c (-126) (-126) (by norm_num))
    Bmem_zero (Bmem_int_c (-84) (-84) (by norm_num))
    Bmem_zero (Bmem_int_c (-9) (-9) (by norm_num)) Bmem_zero Bmem_zero

lemma poly10B_sound_powDiff {r0B : B} {r0 : ℝ} (hr0 : Bmem r0B r0)
    (d : ℕ) (hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 10) :
    (Poly10B.powDiff r0B d).Sound (poly10PowDiffR r0 d) := by
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Poly10B_sound_mk (Bmem_neg (Bmem_powNat hr0 1)) Bmem_one Bmem_zero Bmem_zero Bmem_zero Bmem_zero Bmem_zero Bmem_zero Bmem_zero Bmem_zero Bmem_zero
  · exact Poly10B_sound_mk (Bmem_neg (Bmem_powNat hr0 2)) Bmem_zero Bmem_one Bmem_zero Bmem_zero Bmem_zero Bmem_zero Bmem_zero Bmem_zero Bmem_zero Bmem_zero
  · exact Poly10B_sound_mk (Bmem_neg (Bmem_powNat hr0 3)) Bmem_zero Bmem_zero Bmem_one Bmem_zero Bmem_zero Bmem_zero Bmem_zero Bmem_zero Bmem_zero Bmem_zero
  · exact Poly10B_sound_mk (Bmem_neg (Bmem_powNat hr0 4)) Bmem_zero Bmem_zero Bmem_zero Bmem_one Bmem_zero Bmem_zero Bmem_zero Bmem_zero Bmem_zero Bmem_zero
  · exact Poly10B_sound_mk (Bmem_neg (Bmem_powNat hr0 5)) Bmem_zero Bmem_zero Bmem_zero Bmem_zero Bmem_one Bmem_zero Bmem_zero Bmem_zero Bmem_zero Bmem_zero
  · exact Poly10B_sound_mk (Bmem_neg (Bmem_powNat hr0 6)) Bmem_zero Bmem_zero Bmem_zero Bmem_zero Bmem_zero Bmem_one Bmem_zero Bmem_zero Bmem_zero Bmem_zero
  · exact Poly10B_sound_mk (Bmem_neg (Bmem_powNat hr0 7)) Bmem_zero Bmem_zero Bmem_zero Bmem_zero Bmem_zero Bmem_zero Bmem_one Bmem_zero Bmem_zero Bmem_zero
  · exact Poly10B_sound_mk (Bmem_neg (Bmem_powNat hr0 10)) Bmem_zero Bmem_zero Bmem_zero Bmem_zero Bmem_zero Bmem_zero Bmem_zero Bmem_zero Bmem_zero Bmem_one

lemma poly10B_sound_prodPowDiff {r0B : B} {r0 : ℝ} (hr0 : Bmem r0B r0)
    (a b : ℕ)
    (ha : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 10)
    (hab : a + b = 1 ∨ a + b = 2 ∨ a + b = 3 ∨ a + b = 4 ∨ a + b = 5 ∨ a + b = 6 ∨ a + b = 7 ∨ a + b = 10) :
    (Poly10B.prodPowDiff r0B a b).Sound (poly10ProdPowDiffR r0 a b) :=
  poly10B_sound_add (poly10B_sound_powDiff hr0 a ha)
    (poly10B_sound_scale Bmem_negOne (poly10B_sound_powDiff hr0 (a + b) hab))

/-- Soundness of `affineShift10At` against `BernsteinUr.affineShiftPoly 10`. -/
lemma affineShift10At_sound {rLoB drB : B} {p : Poly10B} {rLo dr : ℝ} {c : Poly10R}
    (hrLo : Bmem rLoB rLo) (hdr : Bmem drB dr) (hp : p.Sound c) (j : Fin 11) :
    Bmem (affineShift10At rLoB drB p j.1) (affineShiftPoly 10 rLo (rLo + dr) c j) := by
  unfold affineShift10At affineShiftPoly
  have hsum : ∀ (k : ℕ) (hk : k ≤ 10) (accB : B) (accR : ℝ), Bmem accB accR →
      Bmem (affineShift10At.sumFrom rLoB drB p j.1 k accB)
        (accR + ∑ m : Fin 11, if j.1 ≤ m.1 ∧ m.1 ≤ k then
          c m * (Nat.choose m.1 j.1 : ℝ) * rLo ^ (m.1 - j.1) * ((rLo + dr) - rLo) ^ j.1 else 0) := by
    intro k
    induction k with
    | zero =>
      intro _ accB accR hacc
      unfold affineShift10At.sumFrom
      by_cases hj0 : j.1 = 0
      · have hblt : Nat.blt 0 j.1 = false := by rw [hj0]; rfl
        rw [if_neg (by rw [hblt]; decide)]
        have hch := Bmem_chooseNat 0 j.1
        have hp0 : Bmem (p.get 0) (c ⟨0, by omega⟩) := hp ⟨0, by omega⟩
        have hpow1 := Bmem_powNat hrLo (Nat.sub 0 j.1)
        have hpow2 := Bmem_powNat hdr j.1
        have hres := Bmem_add hacc (Bmem_mul (Bmem_mul (Bmem_mul hp0 hch) hpow1) hpow2)
        refine Bmem_rw hres ?_
        have hsum0 : (∑ m : Fin 11, if j.1 ≤ m.1 ∧ m.1 ≤ 0 then
            c m * (Nat.choose m.1 j.1 : ℝ) * rLo ^ (m.1 - j.1) * ((rLo + dr) - rLo) ^ j.1 else 0) =
            c ⟨0, by omega⟩ * (Nat.choose 0 j.1 : ℝ) * rLo ^ (Nat.sub 0 j.1) * dr ^ j.1 := by
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp [hj0]
          · intro m _ hm
            have : ¬(m.1 ≤ 0) := fun h0 => hm (Fin.ext (Nat.le_zero.mp h0))
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum0]
      · have hblt : Nat.blt 0 j.1 = true := nat_blt_true (Nat.pos_of_ne_zero hj0)
        rw [if_pos hblt]
        refine Bmem_rw hacc ?_
        have hsum0 : (∑ m : Fin 11, if j.1 ≤ m.1 ∧ m.1 ≤ 0 then
            c m * (Nat.choose m.1 j.1 : ℝ) * rLo ^ (m.1 - j.1) * ((rLo + dr) - rLo) ^ j.1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun m _ => ?_
          rw [if_neg (by omega)]
        rw [hsum0, add_zero]
    | succ k' ih =>
      intro hk accB accR hacc
      unfold affineShift10At.sumFrom
      by_cases hlt : k' + 1 < j.1
      · have hblt : Nat.blt (k' + 1) j.1 = true := nat_blt_true hlt
        rw [if_pos hblt]
        refine Bmem_rw hacc ?_
        have hsum0 : (∑ m : Fin 11, if j.1 ≤ m.1 ∧ m.1 ≤ k' + 1 then
            c m * (Nat.choose m.1 j.1 : ℝ) * rLo ^ (m.1 - j.1) * ((rLo + dr) - rLo) ^ j.1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun m _ => ?_
          rw [if_neg (by omega)]
        rw [hsum0, add_zero]
      · have hblt : Nat.blt (k' + 1) j.1 = false := nat_blt_false hlt
        rw [if_neg (by rw [hblt]; decide)]
        have hch := Bmem_chooseNat (k' + 1) j.1
        have hpk : Bmem (p.get (k' + 1)) (c ⟨k' + 1, by omega⟩) := hp ⟨k' + 1, by omega⟩
        have hpow1 := Bmem_powNat hrLo (Nat.sub (k' + 1) j.1)
        have hpow2 := Bmem_powNat hdr j.1
        have hacc' := Bmem_add hacc (Bmem_mul (Bmem_mul (Bmem_mul hpk hch) hpow1) hpow2)
        have hrec := ih (by omega) _ _ hacc'
        refine Bmem_rw hrec ?_
        have hterm : ∑ m : Fin 11, (if j.1 ≤ m.1 ∧ m.1 ≤ k' + 1 then
            c m * (Nat.choose m.1 j.1 : ℝ) * rLo ^ (m.1 - j.1) * ((rLo + dr) - rLo) ^ j.1 else 0) =
            (∑ m : Fin 11, if j.1 ≤ m.1 ∧ m.1 ≤ k' then
              c m * (Nat.choose m.1 j.1 : ℝ) * rLo ^ (m.1 - j.1) * ((rLo + dr) - rLo) ^ j.1 else 0) +
            c ⟨k' + 1, by omega⟩ * (Nat.choose (k' + 1) j.1 : ℝ) * rLo ^ (k' + 1 - j.1) * ((rLo + dr) - rLo) ^ j.1 := by
          let m0 : Fin 11 := ⟨k' + 1, by omega⟩
          have hm0 : m0.1 = k' + 1 := rfl
          have h1 : c m0 * (Nat.choose m0.1 j.1 : ℝ) * rLo ^ (m0.1 - j.1) * ((rLo + dr) - rLo) ^ j.1 =
              ∑ m : Fin 11, if m = m0 then
                c m * (Nat.choose m.1 j.1 : ℝ) * rLo ^ (m.1 - j.1) * ((rLo + dr) - rLo) ^ j.1 else 0 := by
            rw [Finset.sum_ite_eq' Finset.univ m0]; simp
          rw [show c ⟨k' + 1, by omega⟩ * (Nat.choose (k' + 1) j.1 : ℝ) * rLo ^ (k' + 1 - j.1) * ((rLo + dr) - rLo) ^ j.1 =
              c m0 * (Nat.choose m0.1 j.1 : ℝ) * rLo ^ (m0.1 - j.1) * ((rLo + dr) - rLo) ^ j.1 from rfl,
              h1, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => ?_
          by_cases hm : m = m0
          · subst hm
            have h1' : j.1 ≤ m0.1 ∧ m0.1 ≤ k' + 1 := ⟨by omega, by omega⟩
            have h2' : ¬(j.1 ≤ m0.1 ∧ m0.1 ≤ k') := by omega
            rw [if_pos h1', if_neg h2', if_pos rfl, zero_add]
          · have hne : m.1 ≠ k' + 1 := fun heq => hm (Fin.ext heq)
            have hiff : (j.1 ≤ m.1 ∧ m.1 ≤ k' + 1) ↔ (j.1 ≤ m.1 ∧ m.1 ≤ k') := by omega
            rw [if_neg hm, add_zero, if_congr hiff rfl rfl]
        have hsub : Nat.sub (k' + 1) j.1 = k' + 1 - j.1 := rfl
        rw [hsub, hterm, show (rLo + dr) - rLo = dr by ring]; ring
  refine Bmem_rw (hsum 10 le_rfl B.zero 0 Bmem_zero) ?_
  rw [zero_add]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hm10 : m.1 ≤ 10 := by omega
  simp [hm10]

lemma affineShift10B_sound {rLoB rHiB : B} {p : Poly10B} {rLo rHi : ℝ} {c : Poly10R}
    (hrLo : Bmem rLoB rLo) (hrHi : Bmem rHiB rHi) (hp : p.Sound c) :
    (affineShift10B rLoB rHiB p).Sound (affineShiftPoly 10 rLo rHi c) := by
  intro j
  unfold affineShift10B
  rw [B.withStrict_eq]
  have h := affineShift10At_sound hrLo (Bmem_sub hrHi hrLo) hp j
  rw [show rLo + (rHi - rLo) = rHi by ring] at h
  fin_cases j <;> exact h

lemma bernFromShift10At_sound {q : Poly10B} {qc : Poly10R} (hq : q.Sound qc) (i : Fin 11) :
    Bmem (bernFromShift10At q i.1)
      (∑ j : Fin 11, if j.1 ≤ i.1 then qc j * ((Nat.choose i.1 j.1 : ℝ) / (Nat.choose 10 j.1 : ℝ)) else 0) := by
  unfold bernFromShift10At
  have hsum : ∀ (k : ℕ) (hk : k ≤ i.1) (accB : B) (accR : ℝ), Bmem accB accR →
      Bmem (bernFromShift10At.sumDown q i.1 k accB)
        (accR + ∑ j : Fin 11, if j.1 ≤ k then
          qc j * ((Nat.choose i.1 j.1 : ℝ) / (Nat.choose 10 j.1 : ℝ)) else 0) := by
    intro k
    induction k with
    | zero =>
      intro _ accB accR hacc
      unfold bernFromShift10At.sumDown
      have hres := Bmem_add hacc (Bmem_mul (hq ⟨0, by omega⟩) (Bmem_chooseRat i.1 0))
      refine Bmem_rw hres ?_
      have h0 : ∑ j : Fin 11, (if j.1 ≤ 0 then qc j * ((Nat.choose i.1 j.1 : ℝ) / (Nat.choose 10 j.1 : ℝ)) else 0) =
          qc ⟨0, by omega⟩ * ((Nat.choose i.1 0 : ℝ) / (Nat.choose 10 0 : ℝ)) := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp
        · intro j _ hj; have : ¬(j.1 ≤ 0) := fun h0 => hj (Fin.ext (Nat.le_zero.mp h0)); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h0]
    | succ k' ih =>
      intro hk accB accR hacc
      unfold bernFromShift10At.sumDown
      have hacc' := Bmem_add hacc (Bmem_mul (hq ⟨k' + 1, by omega⟩) (Bmem_chooseRat i.1 (k' + 1)))
      have hrec := ih (by omega) _ _ hacc'
      refine Bmem_rw hrec ?_
      let j0 : Fin 11 := ⟨k' + 1, by omega⟩
      have h1 : qc j0 * ((Nat.choose i.1 j0.1 : ℝ) / (Nat.choose 10 j0.1 : ℝ)) =
          ∑ j : Fin 11, if j = j0 then
            qc j * ((Nat.choose i.1 j.1 : ℝ) / (Nat.choose 10 j.1 : ℝ)) else 0 := by
        rw [Finset.sum_ite_eq' Finset.univ j0]; simp
      have h2 : (∑ j : Fin 11, if j.1 ≤ k' then qc j * ((Nat.choose i.1 j.1 : ℝ) / (Nat.choose 10 j.1 : ℝ)) else 0) +
          (∑ j : Fin 11, if j = j0 then qc j * ((Nat.choose i.1 j.1 : ℝ) / (Nat.choose 10 j.1 : ℝ)) else 0) =
          ∑ j : Fin 11, if j.1 ≤ k' + 1 then qc j * ((Nat.choose i.1 j.1 : ℝ) / (Nat.choose 10 j.1 : ℝ)) else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j = j0
        · subst hj; simp [j0]
        · have hne : j.1 ≠ k' + 1 := fun heq => hj (Fin.ext heq)
          have hiff : j.1 ≤ k' + 1 ↔ j.1 ≤ k' := by omega
          simp [hj, hiff]
      have h1' : qc ⟨k' + 1, by omega⟩ * ((Nat.choose i.1 (k' + 1) : ℝ) / (Nat.choose 10 (k' + 1) : ℝ)) =
          qc j0 * ((Nat.choose i.1 j0.1 : ℝ) / (Nat.choose 10 j0.1 : ℝ)) := rfl
      linarith
  refine Bmem_rw (hsum i.1 le_rfl B.zero 0 Bmem_zero) (by rw [zero_add])

lemma bernCoeff10B_sound {rLoB rHiB : B} {p : Poly10B} {rLo rHi : ℝ} {c : Poly10R}
    (hrLo : Bmem rLoB rLo) (hrHi : Bmem rHiB rHi) (hp : p.Sound c) :
    (bernCoeff10B rLoB rHiB p).Sound (bernCoeff 10 rLo rHi c) := by
  intro i
  unfold bernCoeff10B bernCoeff
  have h := bernFromShift10At_sound (affineShift10B_sound hrLo hrHi hp) i
  fin_cases i <;> exact h

/-! ### `.ok` Propagation through `checkBern10Neg` → `p0.c0.ok = true` (Automatic `dom76`!) -/

lemma poly10B_add_c0_ok {p q : Poly10B} (h : (Poly10B.add p q).c0.ok = true) :
    p.c0.ok = true ∧ q.c0.ok = true :=
  (add_ok_iff p.c0 q.c0).mp h

lemma poly10B_addScaled_c0_ok {p q : Poly10B} {w : B}
    (h : (Poly10B.addScaled p w q).c0.ok = true) :
    p.c0.ok = true ∧ w.ok = true ∧ q.c0.ok = true := by
  obtain ⟨hp, hsq⟩ := poly10B_add_c0_ok h
  obtain ⟨hw, hq⟩ := (mul_ok_iff w q.c0).mp hsq
  exact ⟨hp, hw, hq⟩

private lemma bernFromShift10At_zero_eq (q : Poly10B) :
    bernFromShift10At q 0 =
      B.add B.zero (B.mul (q.get 0) (B.ofRat (Int.ofNat (chooseNat 0 0)) (chooseNat 10 0))) := rfl

private lemma bernFromShift10At_zero_ok {q : Poly10B} (h : (bernFromShift10At q 0).ok = true) :
    q.c0.ok = true := by
  rw [bernFromShift10At_zero_eq] at h
  exact ((mul_ok_iff _ _).mp ((add_ok_iff _ _).mp h).2).1

private lemma sumFrom_zero_0 (rLoB drB : B) (p : Poly10B) (acc : B) :
    affineShift10At.sumFrom rLoB drB p 0 0 acc =
      B.add acc (B.mul (B.mul (B.mul (p.get 0) (B.ofInt (Int.ofNat (chooseNat 0 0))))
        (B.powNat rLoB (Nat.sub 0 0))) (B.powNat drB 0)) := by
  conv_lhs => unfold affineShift10At.sumFrom
  rfl

private lemma sumFrom_zero_succ (rLoB drB : B) (p : Poly10B) (k' : ℕ) (acc : B) :
    affineShift10At.sumFrom rLoB drB p 0 (k' + 1) acc =
      affineShift10At.sumFrom rLoB drB p 0 k'
        (B.add acc (B.mul (B.mul (B.mul (p.get (k' + 1)) (B.ofInt (Int.ofNat (chooseNat (k' + 1) 0))))
          (B.powNat rLoB (Nat.sub (k' + 1) 0))) (B.powNat drB 0))) := by
  conv_lhs => unfold affineShift10At.sumFrom
  have hblt : Nat.blt (k' + 1) 0 = false := rfl
  rw [hblt, if_neg (by decide)]

private lemma affineShift10At_sumFrom_zero_ok (rLoB drB : B) (p : Poly10B) :
    ∀ k acc, (affineShift10At.sumFrom rLoB drB p 0 k acc).ok = true → acc.ok = true ∧ p.c0.ok = true := by
  intro k
  induction k with
  | zero =>
    intro acc h
    rw [sumFrom_zero_0] at h
    obtain ⟨hacc, ht⟩ := (add_ok_iff _ _).mp h
    have h1 := ((mul_ok_iff _ _).mp ht).1
    have h2 := ((mul_ok_iff _ _).mp h1).1
    have h3 := ((mul_ok_iff _ _).mp h2).1
    exact ⟨hacc, h3⟩
  | succ k' ih =>
    intro acc h
    rw [sumFrom_zero_succ] at h
    obtain ⟨hacc', hc0⟩ := ih _ h
    exact ⟨((add_ok_iff _ _).mp hacc').1, hc0⟩

private lemma bernCoeff10B_c0_ok {rLoB rHiB : B} {p : Poly10B}
    (h : (bernCoeff10B rLoB rHiB p).c0.ok = true) : p.c0.ok = true := by
  have heq : (bernCoeff10B rLoB rHiB p).c0 = bernFromShift10At (affineShift10B rLoB rHiB p) 0 := rfl
  rw [heq] at h
  have hq := bernFromShift10At_zero_ok h
  have hqeq : (affineShift10B rLoB rHiB p).c0 = affineShift10At rLoB (B.sub rHiB rLoB) p 0 := by
    unfold affineShift10B; rw [B.withStrict_eq]
  rw [hqeq] at hq
  exact (affineShift10At_sumFrom_zero_ok rLoB (B.sub rHiB rLoB) p 10 B.zero hq).2

lemma checkBern10Neg_p0_c0_ok {bp : BoxParams} {mp : MomPolys10B}
    (h : checkBern10Neg bp mp = true) : mp.p0.c0.ok = true := by
  have hstep : ∀ (b0 : Poly10B) (rest : B),
      b0 = bernCoeff10B bp.rLoB bp.rHiB mp.p0 →
      B.negPred (B.add (b0.get 0) rest) = true →
      mp.p0.c0.ok = true := by
    intro b0 rest hb0 hneg
    have hok := ((add_ok_iff (b0.get 0) rest).mp (B_negPred_ok hneg)).1
    rw [hb0] at hok
    exact bernCoeff10B_c0_ok hok
  exact hstep _ _ rfl (band_eq_true_iff.mp h).1

private lemma addEqContrib10B_0 (bp : BoxParams) (acc : MomPolys10B) (w : B) :
    addEqContrib10B bp acc 0 w = { acc with p0 := Poly10B.add acc.p0 (Poly10B.const w) } := rfl
private lemma addEqContrib10B_1 (bp : BoxParams) (acc : MomPolys10B) (w : B) :
    addEqContrib10B bp acc 1 w = acc := rfl
private lemma addEqContrib10B_2 (bp : BoxParams) (acc : MomPolys10B) (w : B) :
    addEqContrib10B bp acc 2 w = acc := rfl
private lemma addEqContrib10B_3 (bp : BoxParams) (acc : MomPolys10B) (w : B) :
    addEqContrib10B bp acc 3 w = { acc with pV := Poly10B.addScaled acc.pV w (Poly10B.powDiff bp.r0B 1) } := rfl
private lemma addEqContrib10B_4 (bp : BoxParams) (acc : MomPolys10B) (w : B) :
    addEqContrib10B bp acc 4 w =
      (let w3 := B.mul w (B.ofRat 1 3)
       { acc with
         pCy3 := Poly10B.addScaled acc.pCy3 w3 (Poly10B.powDiff bp.r0B 3)
         pY4  := Poly10B.addScaled acc.pY4  w3 (Poly10B.prodPowDiff bp.r0B 1 2) }) := rfl

lemma addEqContrib10B_p0_c0_ok {bp : BoxParams} {acc : MomPolys10B} {j : ℕ} {w : B}
    (hj : j ≤ 4) (h : (addEqContrib10B bp acc j w).p0.c0.ok = true) : acc.p0.c0.ok = true := by
  interval_cases j
  · rw [addEqContrib10B_0] at h; exact (poly10B_add_c0_ok h).1
  · rw [addEqContrib10B_1] at h; exact h
  · rw [addEqContrib10B_2] at h; exact h
  · rw [addEqContrib10B_3] at h; exact h
  · rw [addEqContrib10B_4] at h; exact h

lemma addRowContrib10B_p0_c0_ok {bp : BoxParams} {acc : MomPolys10B} {idx : ℕ} {w : B}
    (hallow : isRowAllowed bp idx = true)
    (h : (addRowContrib10B bp acc idx w).p0.c0.ok = true) :
    acc.p0.c0.ok = true ∧ (evalRowRhsPoly10 bp idx).c0.ok = true := by
  have hbase : ∀ p0 : Poly10B,
      p0 = Poly10B.addScaled acc.p0 w (evalRowRhsPoly10 bp idx) →
      p0.c0.ok = true → acc.p0.c0.ok = true ∧ (evalRowRhsPoly10 bp idx).c0.ok = true := by
    intro p0 hp0 hok; subst hp0
    have ⟨h1, _, h3⟩ := poly10B_addScaled_c0_ok hok
    exact ⟨h1, h3⟩
  have hstep : ∀ (p0 : Poly10B), p0 = Poly10B.addScaled acc.p0 w (evalRowRhsPoly10 bp idx) →
      (addRowContrib10B bp acc idx w).p0.c0.ok = true → p0.c0.ok = true := by
    intro p0 hp0 hok
    have heq : addRowContrib10B bp acc idx w =
        (let r0 := bp.r0B
         let acc' := { acc with p0 := p0 }
         if bnot (isRowAllowed bp idx) then acc'
         else if band (Nat.ble 7 idx) (Nat.ble idx 10) then
           let (b0, v0, sig) := mcCormickSpec bp idx
           let d2 := Poly10B.powDiff r0 2
           let ws := B.mul w sig
           { acc' with
             pDy2 := Poly10B.addScaled acc'.pDy2 (B.neg ws) d2
             pV   := Poly10B.addScaled acc'.pV   (B.mul ws b0) d2
             pBet := Poly10B.addScaled acc'.pBet (B.mul ws v0) d2 }
         else if Nat.beq idx 11 then
           { acc' with
             pV   := Poly10B.addScaled acc'.pV   w (Poly10B.prodPowDiff r0 2 2)
             pBet := Poly10B.addScaled acc'.pBet (B.neg w) (Poly10B.powDiff r0 4) }
         else if Nat.beq idx 12 then
           { acc' with
             pCa := Poly10B.addScaled acc'.pCa w (Poly10B.powDiff r0 2)
             pV  := Poly10B.addScaled acc'.pV  w (Poly10B.prodPowDiff r0 2 1) }
         else if Nat.beq idx 13 then
           let d1 := Poly10B.powDiff r0 1
           let bSum := B.add bp.bLoB bp.bHiB
           let bProd := B.mul bp.bLoB bp.bHiB
           { acc' with
             pDb  := Poly10B.addScaled acc'.pDb  w d1
             pBet := Poly10B.addScaled acc'.pBet (B.neg (B.mul w bSum)) d1
             p0   := Poly10B.addScaled acc'.p0   (B.mul w bProd) d1 }
         else if Nat.beq idx 14 then
           let d1 := Poly10B.powDiff r0 1
           let w4 := B.scalePow2 w (-2)
           let bSum := B.add bp.bLoB bp.bHiB
           let bProd := B.mul bp.bLoB bp.bHiB
           { acc' with
             pDb  := Poly10B.addScaled acc'.pDb  w4 d1
             pCa  := Poly10B.addScaled acc'.pCa  w4 d1
             pBet := Poly10B.addScaled acc'.pBet (B.neg (B.mul w4 bSum)) d1
             p0   := Poly10B.addScaled acc'.p0   (B.mul w4 bProd) d1 }
         else if Nat.beq idx 15 then
           let d2 := Poly10B.powDiff r0 2
           let d3 := Poly10B.powDiff r0 3
           let d21 := Poly10B.prodPowDiff r0 2 1
           let bSum := B.add bp.bLoB bp.bHiB
           let bProd := B.mul bp.bLoB bp.bHiB
           { acc' with
             pB2  := Poly10B.addScaled acc'.pB2  (B.neg w) d2
             pCa  := Poly10B.addScaled acc'.pCa  w d2
             pDb  := Poly10B.addScaled acc'.pDb  w d3
             pV   := Poly10B.addScaled acc'.pV   w d21
             pBet := Poly10B.addScaled acc'.pBet (B.mul w bSum) d21
             p0   := Poly10B.addScaled acc'.p0   (B.neg (B.mul w bProd)) d21 }
         else if Nat.beq idx 16 then
           let d2 := Poly10B.powDiff r0 2
           let d22 := Poly10B.prodPowDiff r0 2 2
           let bSum := B.add bp.bLoB bp.bHiB
           let bProd := B.mul bp.bLoB bp.bHiB
           { acc' with
             pB2  := Poly10B.addScaled acc'.pB2  (B.neg w) d2
             pV   := Poly10B.addScaled acc'.pV   w d22
             pBet := Poly10B.addScaled acc'.pBet (B.mul w bSum) d22
             p0   := Poly10B.addScaled acc'.p0   (B.neg (B.mul w bProd)) d22 }
         else if band (Nat.ble 26 idx) (Nat.ble idx 33) then
           let (z, b0, v0) := coupledDY2Spec bp idx
           let d1 := Poly10B.powDiff r0 1
           let d31 := Poly10B.prodPowDiff r0 3 1
           let bSum := B.add bp.bLoB bp.bHiB
           let bProd := B.mul bp.bLoB bp.bHiB
           let vm := B.scalePow2 (B.add bp.vLoB bp.vHiB) (-1)
           let z2 := B.sq z
           { acc' with
             pDb  := Poly10B.addScaled acc'.pDb  w d1
             pDy2 := Poly10B.addScaled acc'.pDy2 (B.mul w (B.scalePow2 z 1)) d31
             pY4  := Poly10B.addScaled acc'.pY4  (B.mul w z2) d31
             pV   := Poly10B.addScaled acc'.pV   (B.neg (B.mul w (B.add (B.mul (B.scalePow2 z 1) b0)
                                                                        (B.mul (B.scalePow2 z2 1) vm)))) d31
             pBet := Poly10B.addScaled (Poly10B.addScaled acc'.pBet (B.neg (B.mul w bSum)) d1)
                                       (B.neg (B.mul w (B.mul (B.scalePow2 z 1) v0))) d31
             p0   := Poly10B.addScaled (Poly10B.addScaled acc'.p0 (B.mul w bProd) d1)
                                       (B.mul w (B.add (B.mul (B.scalePow2 z 1) (B.mul b0 v0))
                                                       (B.mul z2 (B.sq vm)))) d31 }
         else if band (Nat.ble 34 idx) (Nat.ble idx 37) then
           let z := coupledCY3Z idx
           let z2 := B.sq z
           let (s3, i3) := secPowB bp 3
           let d2 := Poly10B.powDiff r0 2
           let d21 := Poly10B.prodPowDiff r0 2 1
           let d51 := Poly10B.prodPowDiff r0 5 1
           { acc' with
             pCa  := Poly10B.addScaled acc'.pCa w d2
             pV   := Poly10B.addScaled (Poly10B.addScaled acc'.pV w d21)
                                       (B.mul w (B.mul (B.ofRat 3 2) (B.mul z2 s3))) d51
             pCy3 := Poly10B.addScaled acc'.pCy3 (B.mul w (B.scalePow2 z 1)) d51
             pY4  := Poly10B.addScaled acc'.pY4 (B.neg (B.mul w (B.add (B.scalePow2 z 1)
                                                                       (B.mul (B.ofRat 9 4) (B.mul z2 bp.vLoB))))) d51
             pY6  := Poly10B.addScaled acc'.pY6 (B.mul w (B.mul (B.ofRat 3 4) z2)) d51
             p0   := Poly10B.addScaled acc'.p0  (B.mul w (B.mul (B.ofRat 3 2) (B.mul z2 i3))) d51 }
         else if Nat.beq idx 50 then
           let vm := B.scalePow2 (B.add bp.vLoB bp.vHiB) (-1)
           let (s3, _) := secPowB bp 3
           let d5 := Poly10B.powDiff r0 5
           let dk := Poly10B.prodPowDiff r0 3 2
           let dq6 := Poly10B.add (Poly10B.scale B.two (Poly10B.powDiff r0 1))
                       (Poly10B.add (Poly10B.scale (B.ofInt (-5)) (Poly10B.powDiff r0 3))
                                    (Poly10B.scale B.three d5))
           { acc' with
             pCy5 := Poly10B.addScaled acc'.pCy5 (B.div w (B.ofInt 15)) d5
             pCy3 := Poly10B.addScaled acc'.pCy3 (B.mul w (B.mul (B.ofRat 2 3) vm)) dk
             pY4  := Poly10B.addScaled acc'.pY4  (B.neg (B.mul w (B.mul (B.ofRat 1 6) vm))) dk
             pY6  := Poly10B.addScaled acc'.pY6  (B.div w (B.ofInt 30)) dq6
             pV   := Poly10B.addScaled acc'.pV   (B.mul w s3) dk }
         else if Nat.beq idx 51 then
           let vm := B.scalePow2 (B.add bp.vLoB bp.vHiB) (-1)
           let d5 := Poly10B.powDiff r0 5
           let dk := Poly10B.prodPowDiff r0 3 2
           let dq6 := Poly10B.add (Poly10B.scale B.two (Poly10B.powDiff r0 1))
                       (Poly10B.add (Poly10B.scale (B.ofInt (-5)) (Poly10B.powDiff r0 3))
                                    (Poly10B.scale B.three d5))
           { acc' with
             pCy5 := Poly10B.addScaled acc'.pCy5 (B.neg (B.div w (B.ofInt 15))) d5
             pCy3 := Poly10B.addScaled acc'.pCy3 (B.neg (B.mul w (B.mul (B.ofRat 2 3) vm))) dk
             pY4  := Poly10B.addScaled acc'.pY4  (B.mul w (B.mul (B.ofRat 1 6) vm)) dk
             pY6  := Poly10B.addScaled acc'.pY6  (B.neg (B.div w (B.ofInt 30))) dq6
             pV   := Poly10B.addScaled acc'.pV   (B.neg (B.mul w (B.mul B.three (B.sq vm)))) dk }
         else if Nat.beq idx 52 then
           let bm := B.scalePow2 (B.add bp.bLoB bp.bHiB) (-1)
           let vm := B.scalePow2 (B.add bp.vLoB bp.vHiB) (-1)
           let (s2, _) := secPowB bp 2
           let d4 := Poly10B.powDiff r0 4
           let dk2 := Poly10B.prodPowDiff r0 2 2
           let dhs := Poly10B.add (Poly10B.scale (B.ofInt (-4)) (Poly10B.powDiff r0 2))
                                  (Poly10B.scale B.three d4)
           { acc' with
             pDy4 := Poly10B.addScaled acc'.pDy4 (B.div w B.three) d4
             pDy2 := Poly10B.addScaled acc'.pDy2 (B.mul w (B.scalePow2 vm 1)) dk2
             pY4  := Poly10B.addScaled acc'.pY4  (B.div (B.mul w bm) B.three) dhs
             pV   := Poly10B.addScaled acc'.pV   (B.mul w (B.scalePow2 (B.mul bp.bHiB s2) 1)) dk2 }
         else if Nat.beq idx 53 then
           let bm := B.scalePow2 (B.add bp.bLoB bp.bHiB) (-1)
           let vm := B.scalePow2 (B.add bp.vLoB bp.vHiB) (-1)
           let d4 := Poly10B.powDiff r0 4
           let dk2 := Poly10B.prodPowDiff r0 2 2
           let dhs := Poly10B.add (Poly10B.scale (B.ofInt (-4)) (Poly10B.powDiff r0 2))
                                  (Poly10B.scale B.three d4)
           { acc' with
             pDy4 := Poly10B.addScaled acc'.pDy4 (B.neg (B.div w B.three)) d4
             pDy2 := Poly10B.addScaled acc'.pDy2 (B.neg (B.mul w (B.scalePow2 vm 1))) dk2
             pY4  := Poly10B.addScaled acc'.pY4  (B.neg (B.div (B.mul w bm) B.three)) dhs
             pV   := Poly10B.addScaled acc'.pV   (B.neg (B.mul w (B.mul B.four (B.mul bp.bLoB vm)))) dk2 }
         else if band (Nat.ble 58 idx) (Nat.ble idx 66) then
           let (z3, z5) := chaosZ3Z5 idx
           let z32 := B.sq z3
           let z52 := B.sq z5
           let vm := B.scalePow2 (B.add bp.vLoB bp.vHiB) (-1)
           let (s3, i3) := secPowB bp 3
           let (s5, i5) := secPowB bp 5
           let ea := eaB bp
           let d2 := Poly10B.powDiff r0 2
           let d21 := Poly10B.prodPowDiff r0 2 1
           let d51 := Poly10B.prodPowDiff r0 5 1
           let d73 := Poly10B.prodPowDiff r0 7 3
           { acc' with
             pCa  := Poly10B.addScaled acc'.pCa w d2
             pV   := Poly10B.addScaled
                       (Poly10B.addScaled (Poly10B.addScaled acc'.pV w d21)
                         (B.mul w (B.mul (B.ofRat 3 2) (B.mul z32 s3))) d51)
                       (B.mul w (B.add (B.mul (B.ofInt (-30)) (B.mul z5 s3))
                                       (B.mul (B.ofInt 120) (B.mul z52 s5)))) d73
             pCy3 := Poly10B.addScaled
                       (Poly10B.addScaled acc'.pCy3 (B.mul w (B.scalePow2 z3 1)) d51)
                       (B.mul w (B.mul (B.ofInt (-20)) (B.mul z5 vm))) d73
             pCy5 := Poly10B.addScaled acc'.pCy5 (B.mul w (B.scalePow2 z5 1)) d73
             pY4  := Poly10B.addScaled
                       (Poly10B.addScaled acc'.pY4
                         (B.neg (B.mul w (B.add (B.scalePow2 z3 1)
                                                (B.mul (B.ofRat 9 4) (B.mul z32 bp.vLoB))))) d51)
                       (B.mul w (B.mul B.five (B.mul z5 vm))) d73
             pY6  := Poly10B.addScaled
                       (Poly10B.addScaled acc'.pY6 (B.mul w (B.mul (B.ofRat 3 4) z32)) d51)
                       (B.mul w (B.mul B.three z5)) d73
             p0   := Poly10B.addScaled
                       (Poly10B.addScaled acc'.p0 (B.mul w (B.mul (B.ofRat 3 2) (B.mul z32 i3))) d51)
                       (B.mul w (B.add (B.sub (B.mul (B.ofInt (-30)) (B.mul z5 i3))
                                              (B.mul (B.scalePow2 z5 1) ea))
                                       (B.mul (B.ofInt 120) (B.mul z52 i5)))) d73 }
         else acc') := by subst hp0; rfl
    rw [heq, hallow, bnot, bsel_true, if_neg (by decide)] at hok
    by_cases c1 : band (Nat.ble 7 idx) (Nat.ble idx 10) = true
    · rw [if_pos c1] at hok; exact hok
    rw [if_neg c1] at hok
    by_cases c2 : Nat.beq idx 11 = true
    · rw [if_pos c2] at hok; exact hok
    rw [if_neg c2] at hok
    by_cases c3 : Nat.beq idx 12 = true
    · rw [if_pos c3] at hok; exact hok
    rw [if_neg c3] at hok
    by_cases c4 : Nat.beq idx 13 = true
    · rw [if_pos c4] at hok; exact (poly10B_addScaled_c0_ok hok).1
    rw [if_neg c4] at hok
    by_cases c5 : Nat.beq idx 14 = true
    · rw [if_pos c5] at hok; exact (poly10B_addScaled_c0_ok hok).1
    rw [if_neg c5] at hok
    by_cases c6 : Nat.beq idx 15 = true
    · rw [if_pos c6] at hok; exact (poly10B_addScaled_c0_ok hok).1
    rw [if_neg c6] at hok
    by_cases c7 : Nat.beq idx 16 = true
    · rw [if_pos c7] at hok; exact (poly10B_addScaled_c0_ok hok).1
    rw [if_neg c7] at hok
    by_cases c8 : band (Nat.ble 26 idx) (Nat.ble idx 33) = true
    · rw [if_pos c8] at hok; exact (poly10B_addScaled_c0_ok (poly10B_addScaled_c0_ok hok).1).1
    rw [if_neg c8] at hok
    by_cases c9 : band (Nat.ble 34 idx) (Nat.ble idx 37) = true
    · rw [if_pos c9] at hok; exact (poly10B_addScaled_c0_ok hok).1
    rw [if_neg c9] at hok
    by_cases c10 : Nat.beq idx 50 = true
    · rw [if_pos c10] at hok; exact hok
    rw [if_neg c10] at hok
    by_cases c11 : Nat.beq idx 51 = true
    · rw [if_pos c11] at hok; exact hok
    rw [if_neg c11] at hok
    by_cases c12 : Nat.beq idx 52 = true
    · rw [if_pos c12] at hok; exact hok
    rw [if_neg c12] at hok
    by_cases c13 : Nat.beq idx 53 = true
    · rw [if_pos c13] at hok; exact hok
    rw [if_neg c13] at hok
    by_cases c14 : band (Nat.ble 58 idx) (Nat.ble idx 66) = true
    · rw [if_pos c14] at hok; exact (poly10B_addScaled_c0_ok (poly10B_addScaled_c0_ok hok).1).1
    rw [if_neg c14] at hok; exact hok
  exact hbase _ rfl (hstep _ rfl h)

/-! ## 3. `evalRowRhsPoly10`, `MomPolys10R`, `addEqContrib10B` & `addRowContrib10B` Soundness -/

lemma evalRowRhsPoly10_dom76 {bp : BoxParams} {r β v : ℝ} {idx : ℕ}
    (hbp : bp.Sound r β v) (hallow : isRowAllowed bp idx = true)
    (h76 : 76 ≤ idx) (h96 : idx ≤ 96)
    (hok : (evalRowRhsPoly10 bp idx).c0.ok = true) :
    ratReal bp.bHi ^ 2 < rowWMinReal bp := by
  have heq : (evalRowRhsPoly10 bp idx).c0 = evalRowRhsAnchor bp idx := by
    unfold evalRowRhsPoly10
    have hn : ∀ m, m < 76 → Nat.beq idx m = false := fun m hm => by
      cases h : Nat.beq idx m <;> [rfl; (have := Nat.eq_of_beq_eq_true h; omega)]
    have hnb : Nat.ble idx 10 = false := by
      cases h : Nat.ble idx 10 <;> [rfl; (have := Nat.ble_eq.mp h; omega)]
    rw [hallow, bnot, bsel_true, if_neg (by decide), hnb,
        show band (Nat.ble 7 idx) false = false by cases Nat.ble 7 idx <;> rfl,
        hn 11 (by omega), hn 16 (by omega), hn 50 (by omega), hn 51 (by omega),
        hn 52 (by omega), hn 53 (by omega)]
    rfl
  rw [heq] at hok
  exact evalRowRhsAt_dom76 hbp h76 h96 hok

/-- `evalRowRhsPoly10` encloses an exact degree-`≤ 10` polynomial matching `rowRhsReal bp idx r'`. -/
lemma evalRowRhsPoly10_sound {bp : BoxParams} {r β v : ℝ} {idx : ℕ}
    (hbp : bp.Sound r β v) (hallow : isRowAllowed bp idx = true) :
    ∃ c : Poly10R, (evalRowRhsPoly10 bp idx).Sound c ∧
      ∀ r' : ℝ, evalPoly c r' = rowRhsReal bp idx r' := by
  have hvm := Bmem_scalePow2_half (Bmem_add hbp.vLoB_ok hbp.vHiB_ok)
  by_cases h710 : 7 ≤ idx ∧ idx ≤ 10
  · refine ⟨fun k => if k.1 = 0 then (mcCormickReal bp idx).2.2 * ((mcCormickReal bp idx).1 * (mcCormickReal bp idx).2.1)
      else if k.1 = 2 then -((mcCormickReal bp idx).2.2 * ((mcCormickReal bp idx).1 * (mcCormickReal bp idx).2.1)) else 0, ?_, ?_⟩
    · have hcond : band (Nat.ble 7 idx) (Nat.ble idx 10) = true :=
        band_eq_true_iff.mpr ⟨Nat.ble_eq.mpr h710.1, Nat.ble_eq.mpr h710.2⟩
      have hm := Bmem_mcCormickSpec hbp idx
      have hc := Bmem_mul hm.2.2 (Bmem_mul hm.1 hm.2.1)
      unfold evalRowRhsPoly10
      rw [hallow, bnot, bsel_true, if_neg (by decide), if_pos hcond]
      exact Poly10B_sound_mk hc Bmem_zero (Bmem_neg hc) Bmem_zero Bmem_zero Bmem_zero
        Bmem_zero Bmem_zero Bmem_zero Bmem_zero Bmem_zero
    · intro r'
      unfold evalPoly rowRhsReal
      rw [sum_fin11]
      have hn : ∀ m, m < 7 → ¬(idx = m) := fun m hm => by omega
      simp only [hn 0 (by omega), hn 1 (by omega), hn 2 (by omega), hn 3 (by omega),
        hn 4 (by omega), hn 5 (by omega), hn 6 (by omega), h710.2, ↓reduceIte,
        Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num; ring
  have h710b : band (Nat.ble 7 idx) (Nat.ble idx 10) = false := by
    cases h : band (Nat.ble 7 idx) (Nat.ble idx 10)
    · rfl
    · obtain ⟨h1, h2⟩ := band_eq_true_iff.mp h
      exact absurd ⟨Nat.ble_eq.mp h1, Nat.ble_eq.mp h2⟩ h710
  by_cases h1116 : idx = 11 ∨ idx = 16
  · refine ⟨fun k => if k.1 = 4 then 1 else 0, ?_, ?_⟩
    · have hcond : bor (Nat.beq idx 11) (Nat.beq idx 16) = true := by
        rcases h1116 with rfl | rfl <;> decide
      unfold evalRowRhsPoly10
      rw [hallow, bnot, bsel_true, if_neg (by decide), h710b, if_neg (by decide), if_pos hcond]
      exact Poly10B_sound_mk Bmem_zero Bmem_zero Bmem_zero Bmem_zero Bmem_one Bmem_zero
        Bmem_zero Bmem_zero Bmem_zero Bmem_zero Bmem_zero
    · intro r'
      rcases h1116 with rfl | rfl <;>
      · unfold evalPoly rowRhsReal; rw [sum_fin11]; simp
  have h1116b : bor (Nat.beq idx 11) (Nat.beq idx 16) = false := by
    cases h : bor (Nat.beq idx 11) (Nat.beq idx 16)
    · rfl
    · rcases bor_eq_true_iff.mp h with h1 | h2
      · exact absurd (Or.inl (Nat.eq_of_beq_eq_true h1)) h1116
      · exact absurd (Or.inr (Nat.eq_of_beq_eq_true h2)) h1116
  by_cases h50 : idx = 50
  · subst h50
    let c50 : ℝ := secInt (ratReal bp.vLo) (ratReal bp.vHi) 3 + eaReal bp / 15
    refine ⟨fun k => if k.1 = 3 then c50 else if k.1 = 5 then -c50 else 0, ?_, ?_⟩
    · have hc := Bmem_add (secPowB_sound hbp 3).2 (Bmem_div (Bmem_eaB hbp) (Bmem_int_c 15 15 (by norm_num)))
      unfold evalRowRhsPoly10
      rw [hallow, bnot, bsel_true, if_neg (by decide), h710b, if_neg (by decide),
          h1116b, if_neg (by decide), if_pos (by rfl : Nat.beq 50 50 = true)]
      exact Poly10B_sound_mk Bmem_zero Bmem_zero Bmem_zero hc Bmem_zero (Bmem_neg hc)
        Bmem_zero Bmem_zero Bmem_zero Bmem_zero Bmem_zero
    · intro r'
      unfold evalPoly rowRhsReal; rw [sum_fin11]; dsimp only [c50]; simp; ring
  have h50b : Nat.beq idx 50 = false := by
    cases h : Nat.beq idx 50 <;> [rfl; exact absurd (Nat.eq_of_beq_eq_true h) h50]
  by_cases h51 : idx = 51
  · subst h51
    let c51 : ℝ := 2 * ((ratReal bp.vLo + ratReal bp.vHi) / 2) ^ 3 + eaReal bp / 15
    refine ⟨fun k => if k.1 = 3 then c51 else if k.1 = 5 then -c51 else 0, ?_, ?_⟩
    · have hc := Bmem_add (Bmem_scalePow2_two (Bmem_powNat hvm 3))
        (Bmem_div (Bmem_eaB hbp) (Bmem_int_c 15 15 (by norm_num)))
      unfold evalRowRhsPoly10
      rw [hallow, bnot, bsel_true, if_neg (by decide), h710b, if_neg (by decide),
          h1116b, if_neg (by decide), h50b, if_neg (by decide), if_pos (by rfl : Nat.beq 51 51 = true)]
      exact Poly10B_sound_mk Bmem_zero Bmem_zero Bmem_zero hc Bmem_zero (Bmem_neg hc)
        Bmem_zero Bmem_zero Bmem_zero Bmem_zero Bmem_zero
    · intro r'
      unfold evalPoly rowRhsReal; rw [sum_fin11]; dsimp only [c51]; simp; ring
  have h51b : Nat.beq idx 51 = false := by
    cases h : Nat.beq idx 51 <;> [rfl; exact absurd (Nat.eq_of_beq_eq_true h) h51]
  by_cases h52 : idx = 52
  · subst h52
    let m0 : ℝ := 6 * ratReal bp.bHi * secInt (ratReal bp.vLo) (ratReal bp.vHi) 2 + ebReal bp
    let ebet : ℝ := ebetaReal bp
    refine ⟨fun k => if k.1 = 0 then ebet / 3 else if k.1 = 2 then (m0 + 2 * ebet) / 3
      else if k.1 = 4 then (-m0 - 3 * ebet) / 3 else 0, ?_, ?_⟩
    · have hm0 := Bmem_add (Bmem_mul (Bmem_mul Bmem_six hbp.bHiB_ok) (secPowB_sound hbp 2).2) (Bmem_ebB hbp)
      have hebet := Bmem_ebetaB hbp
      have hc0 := Bmem_div hebet Bmem_three
      have hc2 := Bmem_div (Bmem_add hm0 (Bmem_scalePow2_two hebet)) Bmem_three
      have hc4 := Bmem_div (Bmem_sub (Bmem_neg hm0) (Bmem_mul Bmem_three hebet)) Bmem_three
      unfold evalRowRhsPoly10
      rw [hallow, bnot, bsel_true, if_neg (by decide), h710b, if_neg (by decide),
          h1116b, if_neg (by decide), h50b, if_neg (by decide), h51b, if_neg (by decide),
          if_pos (by rfl : Nat.beq 52 52 = true)]
      exact Poly10B_sound_mk hc0 Bmem_zero hc2 Bmem_zero hc4 Bmem_zero
        Bmem_zero Bmem_zero Bmem_zero Bmem_zero Bmem_zero
    · intro r'
      unfold evalPoly rowRhsReal; rw [sum_fin11]; dsimp only [m0, ebet]; simp; ring
  have h52b : Nat.beq idx 52 = false := by
    cases h : Nat.beq idx 52 <;> [rfl; exact absurd (Nat.eq_of_beq_eq_true h) h52]
  by_cases h53 : idx = 53
  · subst h53
    let m0 : ℝ := 6 * ratReal bp.bLo * ((ratReal bp.vLo + ratReal bp.vHi) / 2) ^ 2 + ebReal bp
    let ebet : ℝ := ebetaReal bp
    refine ⟨fun k => if k.1 = 0 then ebet / 3 else if k.1 = 2 then (m0 + 2 * ebet) / 3
      else if k.1 = 4 then (-m0 - 3 * ebet) / 3 else 0, ?_, ?_⟩
    · have hm0 := Bmem_add (Bmem_mul (Bmem_mul Bmem_six hbp.bLoB_ok) (Bmem_sq hvm)) (Bmem_ebB hbp)
      have hebet := Bmem_ebetaB hbp
      have hc0 := Bmem_div hebet Bmem_three
      have hc2 := Bmem_div (Bmem_add hm0 (Bmem_scalePow2_two hebet)) Bmem_three
      have hc4 := Bmem_div (Bmem_sub (Bmem_neg hm0) (Bmem_mul Bmem_three hebet)) Bmem_three
      unfold evalRowRhsPoly10
      rw [hallow, bnot, bsel_true, if_neg (by decide), h710b, if_neg (by decide),
          h1116b, if_neg (by decide), h50b, if_neg (by decide), h51b, if_neg (by decide),
          h52b, if_neg (by decide), if_pos (by rfl : Nat.beq 53 53 = true)]
      exact Poly10B_sound_mk hc0 Bmem_zero hc2 Bmem_zero hc4 Bmem_zero
        Bmem_zero Bmem_zero Bmem_zero Bmem_zero Bmem_zero
    · intro r'
      unfold evalPoly rowRhsReal; rw [sum_fin11]; dsimp only [m0, ebet]; simp; ring
  have h53b : Nat.beq idx 53 = false := by
    cases h : Nat.beq idx 53 <;> [rfl; exact absurd (Nat.eq_of_beq_eq_true h) h53]
  refine ⟨poly10ConstR (rowRhsReal bp idx (ratReal bp.r0)), ?_, ?_⟩
  · have hanc := evalRowRhsAnchor_Bmem hbp hallow
    unfold evalRowRhsPoly10
    rw [hallow, bnot, bsel_true, if_neg (by decide), h710b, if_neg (by decide),
        h1116b, if_neg (by decide), h50b, if_neg (by decide), h51b, if_neg (by decide),
        h52b, if_neg (by decide), h53b, if_neg (by decide)]
    exact poly10B_sound_const hanc
  · intro r'
    rw [evalPoly_poly10ConstR]
    unfold rowRhsReal
    by_cases h6 : idx ≤ 6
    · interval_cases idx <;> simp
    have hn : ∀ m, m ≤ 6 → ¬(idx = m) := fun m hm => by omega
    have h10 : ¬(idx ≤ 10) := by omega
    have h11 : ¬(idx = 11) := fun h => h1116 (Or.inl h)
    have h16 : ¬(idx = 16) := fun h => h1116 (Or.inr h)
    simp only [hn 0 (by omega), hn 1 (by omega), hn 2 (by omega), hn 3 (by omega),
      hn 4 (by omega), hn 5 (by omega), hn 6 (by omega), h10, h11, h16, h50, h51, h52, h53, ↓reduceIte]

/-- Real counterpart of `MomPolys10B`: baseline degree-10 polynomial + 12 `SourceMoment` polynomials. -/
structure MomPolys10R where
  c0 : Poly10R
  cm : SourceMoment → Poly10R

noncomputable def MomPolys10R.eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : MomPolys10R) (S : SectionLaw ι) (r : ℝ) : ℝ :=
  evalPoly M.c0 r + ∑ m : SourceMoment, evalPoly (M.cm m) r * m.eval S r

def MomPolys10R.addP0 (M : MomPolys10R) (s : ℝ) (q : Poly10R) : MomPolys10R :=
  { M with c0 := poly10AddR M.c0 (poly10ScaleR s q) }

def MomPolys10R.addMom (M : MomPolys10R) (m₀ : SourceMoment) (s : ℝ) (q : Poly10R) : MomPolys10R :=
  { M with cm := fun m => if m = m₀ then poly10AddR (M.cm m) (poly10ScaleR s q) else M.cm m }

lemma MomPolys10R.eval_addP0 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : MomPolys10R) (S : SectionLaw ι) (r s : ℝ) (q : Poly10R) :
    (M.addP0 s q).eval S r = M.eval S r + s * evalPoly q r := by
  unfold MomPolys10R.eval MomPolys10R.addP0
  rw [evalPoly_poly10AddR, evalPoly_poly10ScaleR]; ring

lemma MomPolys10R.eval_addMom {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : MomPolys10R) (S : SectionLaw ι) (r : ℝ) (m₀ : SourceMoment) (s : ℝ) (q : Poly10R) :
    (M.addMom m₀ s q).eval S r = M.eval S r + (s * evalPoly q r) * m₀.eval S r := by
  unfold MomPolys10R.eval MomPolys10R.addMom
  have hsum : (∑ m : SourceMoment,
      evalPoly (if m = m₀ then poly10AddR (M.cm m) (poly10ScaleR s q) else M.cm m) r * m.eval S r) =
      (∑ m : SourceMoment, evalPoly (M.cm m) r * m.eval S r) + (s * evalPoly q r) * m₀.eval S r := by
    have h1 : (s * evalPoly q r) * m₀.eval S r =
        ∑ m : SourceMoment, if m = m₀ then (s * evalPoly q r) * m.eval S r else 0 := by
      rw [Finset.sum_ite_eq' Finset.univ m₀]; simp
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : m = m₀
    · subst hm; simp only [↓reduceIte, evalPoly_poly10AddR, evalPoly_poly10ScaleR]; ring
    · simp [hm]
  rw [hsum]; ring

/-- Componentwise Ball96 soundness of `MomPolys10B` against `MomPolys10R`. -/
def _root_.YuQ9.Cert.Base97Eval.MomPolys10B.Sound (mp : MomPolys10B) (M : MomPolys10R) : Prop :=
  mp.p0.Sound M.c0 ∧ M.cm .one = poly10ZeroR ∧
  mp.pBet.Sound (M.cm .beta) ∧ mp.pV.Sound (M.cm .v) ∧ mp.pB2.Sound (M.cm .b2) ∧
  mp.pDb.Sound (M.cm .db) ∧ mp.pCa.Sound (M.cm .ca) ∧ mp.pY4.Sound (M.cm .y4) ∧
  mp.pY6.Sound (M.cm .y6) ∧ mp.pDy2.Sound (M.cm .dy2) ∧ mp.pDy4.Sound (M.cm .dy4) ∧
  mp.pCy5.Sound (M.cm .cy5) ∧ mp.pCy3.Sound (M.cm .cy3)

lemma momPolys_init_sound {extraRhsB : B} {extraRhs : ℝ} (he : Bmem extraRhsB extraRhs) :
    (MomPolys10B.init extraRhsB).Sound
      ⟨poly10AddR poly10NegF9R (poly10ConstR extraRhs), fun _ => poly10ZeroR⟩ :=
  ⟨poly10B_sound_add poly10B_sound_negF9 (poly10B_sound_const he), rfl,
   poly10B_sound_zero, poly10B_sound_zero, poly10B_sound_zero, poly10B_sound_zero,
   poly10B_sound_zero, poly10B_sound_zero, poly10B_sound_zero, poly10B_sound_zero,
   poly10B_sound_zero, poly10B_sound_zero, poly10B_sound_zero⟩

/-- Real evaluation of a sparse equality linear combination. -/
noncomputable def evalEqListReal (eqs : List (ℕ × RatPair)) (r c d a b y : ℝ) : ℝ :=
  (eqs.map fun (j, q) => ratReal q * eqPolyReal r c d a b y j).sum

/-- Real evaluation of a sparse active-row linear combination. -/
noncomputable def evalRowListReal (bp : BoxParams) (lam : List (ℕ × RatPair)) (r c d a b y : ℝ) : ℝ :=
  (lam.map fun (idx, q) => ratReal q * rowPolyReal bp idx r c d a b y).sum

lemma evalEqListReal_reflect (eqs : List (ℕ × RatPair)) (r c d a b y : ℝ) :
    evalEqListReal eqs r (-c) d (-a) b (-y) = evalEqListReal eqs r c d a b y := by
  unfold evalEqListReal; congr 1; apply List.map_congr_left
  intro p _; rcases p with ⟨j, q⟩; simp only [eqPolyReal_reflect]

lemma evalRowListReal_reflect (bp : BoxParams) (lam : List (ℕ × RatPair)) (r c d a b y : ℝ) :
    evalRowListReal bp lam r (-c) d (-a) b (-y) = evalRowListReal bp lam r c d a b y := by
  unfold evalRowListReal
  exact congrArg List.sum (List.map_congr_left fun p _ => by rcases p with ⟨idx, q⟩; dsimp only; rw [rowPolyReal_reflect])

/-- Soundness of one step `addEqContrib10B` against `E_eqPolyReal` + `BernsteinUr.diff_eq_h3/h4`. -/
lemma addEqContrib10B_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) {bp : BoxParams} {r w : ℝ} {j : ℕ} {wB : B}
    {acc : MomPolys10B} {M : MomPolys10R}
    (hbp : bp.Sound r S.β S.v) (hj : j ≤ 4) (hw : Bmem wB w) (hM : acc.Sound M) :
    ∃ M' : MomPolys10R, (addEqContrib10B bp acc j wB).Sound M' ∧
      w * E (fun z => eqPolyReal (ratReal bp.r0) (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) j) =
        M'.eval S r - M.eval S r := by
  rcases hM with ⟨hp0, h1, hBet, hV, hB2, hDb, hCa, hY4, hY6, hDy2, hDy4, hCy5, hCy3⟩
  have hr0 := hbp.r0B_ok
  interval_cases j
  · rw [addEqContrib10B_0]
    refine ⟨M.addP0 1 (poly10ConstR w), ?_, ?_⟩
    · refine ⟨?_, h1, hBet, hV, hB2, hDb, hCa, hY4, hY6, hDy2, hDy4, hCy5, hCy3⟩
      exact Poly10B_sound_rw (poly10B_sound_add hp0 (poly10B_sound_const hw))
        (fun k => by simp [MomPolys10R.addP0, poly10AddR, poly10ScaleR])
    · rw [MomPolys10R.eval_addP0, evalPoly_poly10ConstR]
      simp only [eqPolyReal, E_const]; ring
  · rw [addEqContrib10B_1]
    refine ⟨M, ⟨hp0, h1, hBet, hV, hB2, hDb, hCa, hY4, hY6, hDy2, hDy4, hCy5, hCy3⟩, ?_⟩
    have h1' := E_eqPolyReal S r (show 1 ≤ 4 by omega)
    simp only [eqPolyReal, eqRhsReal] at h1' ⊢; rw [h1']; ring
  · rw [addEqContrib10B_2]
    refine ⟨M, ⟨hp0, h1, hBet, hV, hB2, hDb, hCa, hY4, hY6, hDy2, hDy4, hCy5, hCy3⟩, ?_⟩
    have h2' := E_eqPolyReal S r (show 2 ≤ 4 by omega)
    simp only [eqPolyReal, eqRhsReal] at h2' ⊢; rw [h2']; ring
  · rw [addEqContrib10B_3]
    refine ⟨M.addMom .v w (poly10PowDiffR (ratReal bp.r0) 1), ?_, ?_⟩
    · refine ⟨hp0, h1, hBet, ?_, hB2, hDb, hCa, hY4, hY6, hDy2, hDy4, hCy5, hCy3⟩
      exact Poly10B_sound_rw (poly10B_sound_addScaled hV hw (poly10B_sound_powDiff hr0 1 (by decide)))
        (fun k => by simp [MomPolys10R.addMom])
    · rw [MomPolys10R.eval_addMom, evalPoly_powDiff_1]
      have h3r := E_eqPolyReal S r (show 3 ≤ 4 by omega)
      have hd3 := diff_eq_h3 S r (ratReal bp.r0)
      have hsub : E (fun z => eqPolyReal (ratReal bp.r0) (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) 3) -
          E (fun z => eqPolyReal r (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) 3) =
          (r - ratReal bp.r0) * S.v := by rw [← E_sub]; exact hd3
      simp only [eqRhsReal] at h3r
      rw [h3r, sub_zero] at hsub
      have hmv : SourceMoment.eval S r .v = S.v := rfl
      rw [hmv, hsub]; ring
  · rw [addEqContrib10B_4]
    refine ⟨(M.addMom .cy3 (w * (1 / 3)) (poly10PowDiffR (ratReal bp.r0) 3)).addMom .y4
        (w * (1 / 3)) (poly10ProdPowDiffR (ratReal bp.r0) 1 2), ?_, ?_⟩
    · have hw3 := Bmem_mul hw (Bmem_rat_c 1 3 (1 / 3) (by norm_num))
      refine ⟨hp0, h1, hBet, hV, hB2, hDb, hCa, ?_, hY6, hDy2, hDy4, hCy5, ?_⟩
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hY4 hw3 (poly10B_sound_prodPowDiff hr0 1 2 (by decide) (by decide)))
          (fun k => by simp [MomPolys10R.addMom])
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hCy3 hw3 (poly10B_sound_powDiff hr0 3 (by decide)))
          (fun k => by simp [MomPolys10R.addMom])
    · rw [MomPolys10R.eval_addMom, MomPolys10R.eval_addMom, evalPoly_powDiff_3, evalPoly_prodPowDiff_1_2]
      have h4r := E_eqPolyReal S r (show 4 ≤ 4 by omega)
      have hd4 := diff_eq_h4 S r (ratReal bp.r0)
      have hsub : E (fun z => eqPolyReal (ratReal bp.r0) (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) 4) -
          E (fun z => eqPolyReal r (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) 4) =
          ((r ^ 3 - ratReal bp.r0 ^ 3) / 3) * E (fun z => S.c z * S.Y z ^ 3) +
          ((r * (1 - r ^ 2) - ratReal bp.r0 * (1 - ratReal bp.r0 ^ 2)) / 3) * E (fun z => S.Y z ^ 4) := by
        rw [← E_sub]; exact hd4
      simp only [eqRhsReal] at h4r
      rw [h4r, sub_zero] at hsub
      have hm1 : SourceMoment.eval S r .cy3 = E (fun z => S.c z * S.Y z ^ 3) := rfl
      have hm2 : SourceMoment.eval S r .y4 = E (fun z => S.Y z ^ 4) := rfl
      rw [hm1, hm2, hsub]; ring

/-- Helper: `rowPolyReal` is `r`-independent for all active rows outside `{7..16, 26..37, 50..53, 58..66}`. -/
lemma rowPolyReal_r_indep (bp : BoxParams) {idx : ℕ} (r r₀ c d a b y : ℝ)
    (h1 : ¬(7 ≤ idx ∧ idx ≤ 10)) (h11 : idx ≠ 11) (h12 : idx ≠ 12) (h13 : idx ≠ 13)
    (h14 : idx ≠ 14) (h15 : idx ≠ 15) (h16 : idx ≠ 16)
    (h26 : ¬(26 ≤ idx ∧ idx ≤ 33)) (h34 : ¬(34 ≤ idx ∧ idx ≤ 37))
    (h50 : idx ≠ 50) (h51 : idx ≠ 51) (h52 : idx ≠ 52) (h53 : idx ≠ 53)
    (h58 : ¬(58 ≤ idx ∧ idx ≤ 66)) :
    rowPolyReal bp idx r₀ c d a b y = rowPolyReal bp idx r c d a b y := by
  unfold rowPolyReal
  by_cases h6 : idx ≤ 6
  · interval_cases idx <;> simp
  have hn6 : ∀ m, m ≤ 6 → ¬(idx = m) := fun m hm => by omega
  have h10 : ¬(idx ≤ 10) := by omega
  simp only [hn6 0 (by omega), hn6 1 (by omega), hn6 2 (by omega), hn6 3 (by omega),
    hn6 4 (by omega), hn6 5 (by omega), hn6 6 (by omega), h10, h11, h12, h13, h14, h15, h16, ↓reduceIte]
  by_cases h25 : idx ≤ 25
  · by_cases h21 : idx ≤ 21
    · simp only [h21, ↓reduceIte]
    · interval_cases idx <;> simp
  have hn25 : ∀ m, m ≤ 25 → ¬(idx = m) := fun m hm => by omega
  have h21 : ¬(idx ≤ 21) := by omega
  have h33 : ¬(idx ≤ 33) := by omega
  have h37 : ¬(idx ≤ 37) := by omega
  simp only [h21, hn25 22 (by omega), hn25 23 (by omega), hn25 24 (by omega), hn25 25 (by omega),
    h33, h37, ↓reduceIte]
  by_cases h40 : idx < 40
  · simp only [h40, ↓reduceIte]
  simp only [h40, ↓reduceIte]
  by_cases h49 : idx ≤ 49
  · simp only [h49, ↓reduceIte]
  simp only [h49, h50, h51, h52, h53, ↓reduceIte]
  by_cases h54 : idx = 54
  · simp only [h54, ↓reduceIte]
  simp only [h54, ↓reduceIte]
  by_cases h57 : idx ≤ 57
  · simp only [h57, ↓reduceIte]
  have h66 : ¬(idx ≤ 66) := by omega
  simp only [h57, h66, ↓reduceIte]

/-- Soundness of one step `addRowContrib10B` against `E_rowPolyReal_le` + `BernsteinUr.diff_row*`. -/
lemma addRowContrib10B_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) {bp : BoxParams} {r w : ℝ} {idx : ℕ} {wB : B}
    {acc : MomPolys10B} {M : MomPolys10R}
    (hbp : bp.Sound r S.β S.v) (hallow : isRowAllowed bp idx = true)
    (hw_nn : 0 ≤ w) (hw : Bmem wB w)
    (hdom76 : 76 ≤ idx → idx ≤ 96 → ratReal bp.bHi ^ 2 < rowWMinReal bp)
    (hM : acc.Sound M) :
    ∃ M' : MomPolys10R, (addRowContrib10B bp acc idx wB).Sound M' ∧
      w * E (fun z => rowPolyReal bp idx (ratReal bp.r0) (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) ≤
        M'.eval S r - M.eval S r := by
  obtain ⟨cRhs, hcRhs_s, hcRhs_ev⟩ := evalRowRhsPoly10_sound hbp hallow
  have hE_le := E_rowPolyReal_le S hbp hallow hdom76
  have hr0 := hbp.r0B_ok
  let acc0 := { acc with p0 := Poly10B.addScaled acc.p0 wB (evalRowRhsPoly10 bp idx) }
  let M0 := M.addP0 w cRhs
  have hM0 : acc0.Sound M0 := by
    rcases hM with ⟨hp0, h1, hBet, hV, hB2, hDb, hCa, hY4, hY6, hDy2, hDy4, hCy5, hCy3⟩
    exact ⟨poly10B_sound_addScaled hp0 hw hcRhs_s, h1, hBet, hV, hB2, hDb, hCa, hY4, hY6, hDy2, hDy4, hCy5, hCy3⟩
  have hM0_ev : M0.eval S r - M.eval S r = w * rowRhsReal bp idx r := by
    rw [MomPolys10R.eval_addP0, hcRhs_ev r]; ring
  have hbase_step : ∀ (M' : MomPolys10R),
      w * E (fun z => rowPolyReal bp idx (ratReal bp.r0) (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) -
                      rowPolyReal bp idx r (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) =
        M'.eval S r - M0.eval S r →
      w * E (fun z => rowPolyReal bp idx (ratReal bp.r0) (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) ≤
        M'.eval S r - M.eval S r := by
    intro M' hdiff
    have hsplit : E (fun z => rowPolyReal bp idx (ratReal bp.r0) (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) =
        E (fun z => rowPolyReal bp idx r (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) +
        E (fun z => rowPolyReal bp idx (ratReal bp.r0) (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) -
                    rowPolyReal bp idx r (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) := by
      rw [E_sub]; ring
    have hw_le : w * E (fun z => rowPolyReal bp idx r (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) ≤
        w * rowRhsReal bp idx r := mul_le_mul_of_nonneg_left hE_le hw_nn
    rw [hsplit, mul_add]; linarith
  have hbSum := Bmem_add hbp.bLoB_ok hbp.bHiB_ok
  have hbProd := Bmem_mul hbp.bLoB_ok hbp.bHiB_ok
  have hbm := Bmem_scalePow2_half hbSum
  have hvm := Bmem_scalePow2_half (Bmem_add hbp.vLoB_ok hbp.vHiB_ok)
  rcases hM0 with ⟨hp0, h1, hBet, hV, hB2, hDb, hCa, hY4, hY6, hDy2, hDy4, hCy5, hCy3⟩
  unfold addRowContrib10B
  rw [hallow, bnot, bsel_true, if_neg (by decide)]
  by_cases h710 : 7 ≤ idx ∧ idx ≤ 10
  · have hcond : band (Nat.ble 7 idx) (Nat.ble idx 10) = true :=
      band_eq_true_iff.mpr ⟨Nat.ble_eq.mpr h710.1, Nat.ble_eq.mpr h710.2⟩
    rw [if_pos hcond]
    have hm := Bmem_mcCormickSpec hbp idx
    let b0 := (mcCormickReal bp idx).1; let v0 := (mcCormickReal bp idx).2.1; let sig := (mcCormickReal bp idx).2.2
    let d2 := poly10PowDiffR (ratReal bp.r0) 2
    let M' := ((M0.addMom .dy2 (-(w * sig)) d2).addMom .v ((w * sig) * b0) d2).addMom .beta ((w * sig) * v0) d2
    refine ⟨M', ?_, hbase_step M' ?_⟩
    · have hws := Bmem_mul hw hm.2.2; have hd2 := poly10B_sound_powDiff hr0 2 (by decide)
      refine ⟨hp0, h1, ?_, ?_, hB2, hDb, hCa, hY4, hY6, ?_, hDy4, hCy5, hCy3⟩
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hBet (Bmem_mul hws hm.2.1) hd2) (fun _ => by simp only [M', MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hV (Bmem_mul hws hm.1) hd2) (fun _ => by simp only [M', MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hDy2 (Bmem_neg hws) hd2) (fun _ => by simp only [M', MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
    · simp only [M', MomPolys10R.eval_addMom, d2, evalPoly_powDiff_2]
      have hrow : ∀ t z, rowPolyReal bp idx t (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) =
          sig * (-(S.b r z - t ^ 2 * S.d z) * S.Y z ^ 2 + (1 - t ^ 2) * (b0 * S.Y z ^ 2 + v0 * S.d z)) := by
        intro t z; unfold rowPolyReal
        have hn : ∀ m, m < 7 → ¬(idx = m) := fun m hm => by omega
        simp only [hn 0 (by omega), hn 1 (by omega), hn 2 (by omega), hn 3 (by omega),
          hn 4 (by omega), hn 5 (by omega), hn 6 (by omega), h710.2, ↓reduceIte]
        rfl
      simp_rw [hrow]; rw [diff_row7_10 S r (ratReal bp.r0) sig b0 v0]
      simp only [SourceMoment.eval]; ring
  have h710b : band (Nat.ble 7 idx) (Nat.ble idx 10) = false := by
    cases h : band (Nat.ble 7 idx) (Nat.ble idx 10)
    · rfl
    · obtain ⟨a1, a2⟩ := band_eq_true_iff.mp h; exact absurd ⟨Nat.ble_eq.mp a1, Nat.ble_eq.mp a2⟩ h710
  rw [if_neg (by rw [h710b]; decide)]
  by_cases h11 : idx = 11
  · subst h11; rw [if_pos (by rfl : Nat.beq 11 11 = true)]
    let M' := (M0.addMom .v w (poly10ProdPowDiffR (ratReal bp.r0) 2 2)).addMom .beta (-w) (poly10PowDiffR (ratReal bp.r0) 4)
    refine ⟨M', ?_, hbase_step M' ?_⟩
    · refine ⟨hp0, h1, ?_, ?_, hB2, hDb, hCa, hY4, hY6, hDy2, hDy4, hCy5, hCy3⟩
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hBet (Bmem_neg hw) (poly10B_sound_powDiff hr0 4 (by decide))) (fun _ => by simp only [M', MomPolys10R.addMom, ↓reduceIte, reduceCtorEq])
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hV hw (poly10B_sound_prodPowDiff hr0 2 2 (by decide) (by decide))) (fun _ => by simp only [M', MomPolys10R.addMom, ↓reduceIte, reduceCtorEq])
    · simp only [M', MomPolys10R.eval_addMom, evalPoly_powDiff_4, evalPoly_prodPowDiff_2_2]
      have hrow : ∀ t z, rowPolyReal bp 11 t (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) =
          S.a r z ^ 2 - t ^ 2 * (1 - t ^ 2) * S.Y z ^ 2 + t ^ 4 * S.d z := fun t z => by unfold rowPolyReal; simp
      simp_rw [hrow]; rw [diff_row11 S r (ratReal bp.r0)]; simp only [SourceMoment.eval]; ring
  have h11b : Nat.beq idx 11 = false := by cases h : Nat.beq idx 11 <;> [rfl; exact absurd (Nat.eq_of_beq_eq_true h) h11]
  rw [if_neg (by rw [h11b]; decide)]
  by_cases h12 : idx = 12
  · subst h12; rw [if_pos (by rfl : Nat.beq 12 12 = true)]
    let M' := (M0.addMom .ca w (poly10PowDiffR (ratReal bp.r0) 2)).addMom .v w (poly10ProdPowDiffR (ratReal bp.r0) 2 1)
    refine ⟨M', ?_, hbase_step M' ?_⟩
    · refine ⟨hp0, h1, hBet, ?_, hB2, hDb, ?_, hY4, hY6, hDy2, hDy4, hCy5, hCy3⟩
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hV hw (poly10B_sound_prodPowDiff hr0 2 1 (by decide) (by decide))) (fun _ => by simp only [M', MomPolys10R.addMom, ↓reduceIte, reduceCtorEq])
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hCa hw (poly10B_sound_powDiff hr0 2 (by decide))) (fun _ => by simp only [M', MomPolys10R.addMom, ↓reduceIte, reduceCtorEq])
    · simp only [M', MomPolys10R.eval_addMom, evalPoly_powDiff_2, evalPoly_prodPowDiff_2_1]
      have hrow : ∀ t z, rowPolyReal bp 12 t (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) =
          S.a r z ^ 2 - t ^ 2 * (S.c z * S.a r z) - t ^ 2 * (1 - t) * S.Y z ^ 2 := fun t z => by unfold rowPolyReal; simp
      simp_rw [hrow]; rw [diff_row12 S r (ratReal bp.r0)]; simp only [SourceMoment.eval]; ring
  have h12b : Nat.beq idx 12 = false := by cases h : Nat.beq idx 12 <;> [rfl; exact absurd (Nat.eq_of_beq_eq_true h) h12]
  rw [if_neg (by rw [h12b]; decide)]
  by_cases h13 : idx = 13
  · subst h13; rw [if_pos (by rfl : Nat.beq 13 13 = true)]
    let d1 := poly10PowDiffR (ratReal bp.r0) 1
    let M' := ((M0.addMom .db w d1).addMom .beta (-(w * (ratReal bp.bLo + ratReal bp.bHi))) d1).addP0
      (w * (ratReal bp.bLo * ratReal bp.bHi)) d1
    refine ⟨M', ?_, hbase_step M' ?_⟩
    · have hd1 := poly10B_sound_powDiff hr0 1 (by decide)
      refine ⟨?_, h1, ?_, hV, hB2, ?_, hCa, hY4, hY6, hDy2, hDy4, hCy5, hCy3⟩
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hp0 (Bmem_mul hw hbProd) hd1) (fun _ => by simp only [M', MomPolys10R.addP0, MomPolys10R.addMom]; rfl)
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hBet (Bmem_neg (Bmem_mul hw hbSum)) hd1) (fun _ => by simp only [M', MomPolys10R.addP0, MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hDb hw hd1) (fun _ => by simp only [M', MomPolys10R.addP0, MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
    · simp only [M', MomPolys10R.eval_addP0, MomPolys10R.eval_addMom, d1, evalPoly_powDiff_1]
      have hrow : ∀ t z, rowPolyReal bp 13 t (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) =
          S.b r z ^ 2 - t * (S.d z * S.b r z) - (1 - t) * CB (ratReal bp.bLo) (ratReal bp.bHi) (S.d z) :=
        fun t z => by unfold rowPolyReal; simp
      simp_rw [hrow]; rw [diff_row13 S r (ratReal bp.r0) (ratReal bp.bLo) (ratReal bp.bHi)]
      simp only [SourceMoment.eval]; ring
  have h13b : Nat.beq idx 13 = false := by cases h : Nat.beq idx 13 <;> [rfl; exact absurd (Nat.eq_of_beq_eq_true h) h13]
  rw [if_neg (by rw [h13b]; decide)]
  by_cases h14 : idx = 14
  · subst h14; rw [if_pos (by rfl : Nat.beq 14 14 = true)]
    let d1 := poly10PowDiffR (ratReal bp.r0) 1
    let w4 := w / 4
    let M' := (((M0.addMom .db w4 d1).addMom .ca w4 d1).addMom .beta (-(w4 * (ratReal bp.bLo + ratReal bp.bHi))) d1).addP0
      (w4 * (ratReal bp.bLo * ratReal bp.bHi)) d1
    refine ⟨M', ?_, hbase_step M' ?_⟩
    · have hd1 := poly10B_sound_powDiff hr0 1 (by decide); have hw4 := Bmem_scalePow2_qtr hw
      refine ⟨?_, h1, ?_, hV, hB2, ?_, ?_, hY4, hY6, hDy2, hDy4, hCy5, hCy3⟩
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hp0 (Bmem_mul hw4 hbProd) hd1) (fun _ => by simp only [M', MomPolys10R.addP0, MomPolys10R.addMom]; rfl)
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hBet (Bmem_neg (Bmem_mul hw4 hbSum)) hd1) (fun _ => by simp only [M', MomPolys10R.addP0, MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hDb hw4 hd1) (fun _ => by simp only [M', MomPolys10R.addP0, MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hCa hw4 hd1) (fun _ => by simp only [M', MomPolys10R.addP0, MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
    · simp only [M', MomPolys10R.eval_addP0, MomPolys10R.eval_addMom, d1, w4, evalPoly_powDiff_1]
      have hrow : ∀ t z, rowPolyReal bp 14 t (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) =
          (1 / 4 : ℝ) * ((1 - S.b r z) ^ 2 + S.a r z ^ 2 - t * ((1 - S.d z) * (1 - S.b r z) + S.c z * S.a r z) -
            (1 - t) * (1 - 2 * S.d z + CB (ratReal bp.bLo) (ratReal bp.bHi) (S.d z))) :=
        fun t z => by unfold rowPolyReal; simp
      simp_rw [hrow, ← mul_sub, E_smul]
      rw [diff_row14 S r (ratReal bp.r0) (ratReal bp.bLo) (ratReal bp.bHi)]
      simp only [SourceMoment.eval]; ring
  have h14b : Nat.beq idx 14 = false := by cases h : Nat.beq idx 14 <;> [rfl; exact absurd (Nat.eq_of_beq_eq_true h) h14]
  rw [if_neg (by rw [h14b]; decide)]
  by_cases h15 : idx = 15
  · subst h15; rw [if_pos (by rfl : Nat.beq 15 15 = true)]
    let d2 := poly10PowDiffR (ratReal bp.r0) 2; let d3 := poly10PowDiffR (ratReal bp.r0) 3
    let d21 := poly10ProdPowDiffR (ratReal bp.r0) 2 1
    let M' := (((((M0.addMom .b2 (-w) d2).addMom .ca w d2).addMom .db w d3).addMom .v w d21).addMom
      .beta (w * (ratReal bp.bLo + ratReal bp.bHi)) d21).addP0 (-(w * (ratReal bp.bLo * ratReal bp.bHi))) d21
    refine ⟨M', ?_, hbase_step M' ?_⟩
    · have hd2 := poly10B_sound_powDiff hr0 2 (by decide); have hd3 := poly10B_sound_powDiff hr0 3 (by decide)
      have hd21 := poly10B_sound_prodPowDiff hr0 2 1 (by decide) (by decide)
      refine ⟨?_, h1, ?_, ?_, ?_, ?_, ?_, hY4, hY6, hDy2, hDy4, hCy5, hCy3⟩
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hp0 (Bmem_neg (Bmem_mul hw hbProd)) hd21) (fun _ => by simp only [M', MomPolys10R.addP0, MomPolys10R.addMom]; rfl)
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hBet (Bmem_mul hw hbSum) hd21) (fun _ => by simp only [M', MomPolys10R.addP0, MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hV hw hd21) (fun _ => by simp only [M', MomPolys10R.addP0, MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hB2 (Bmem_neg hw) hd2) (fun _ => by simp only [M', MomPolys10R.addP0, MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hDb hw hd3) (fun _ => by simp only [M', MomPolys10R.addP0, MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hCa hw hd2) (fun _ => by simp only [M', MomPolys10R.addP0, MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
    · simp only [M', MomPolys10R.eval_addP0, MomPolys10R.eval_addMom, d2, d3, d21,
        evalPoly_powDiff_2, evalPoly_powDiff_3, evalPoly_prodPowDiff_2_1]
      have hrow : ∀ t z, rowPolyReal bp 15 t (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) =
          S.a r z ^ 2 + t ^ 2 * S.b r z ^ 2 - t ^ 2 * (S.c z * S.a r z + t * (S.d z * S.b r z)) -
            t ^ 2 * (1 - t) * (CB (ratReal bp.bLo) (ratReal bp.bHi) (S.d z) + S.Y z ^ 2) :=
        fun t z => by unfold rowPolyReal; simp
      simp_rw [hrow]; rw [diff_row15 S r (ratReal bp.r0) (ratReal bp.bLo) (ratReal bp.bHi)]
      simp only [SourceMoment.eval]; ring
  have h15b : Nat.beq idx 15 = false := by cases h : Nat.beq idx 15 <;> [rfl; exact absurd (Nat.eq_of_beq_eq_true h) h15]
  rw [if_neg (by rw [h15b]; decide)]
  by_cases h16 : idx = 16
  · subst h16; rw [if_pos (by rfl : Nat.beq 16 16 = true)]
    let d2 := poly10PowDiffR (ratReal bp.r0) 2; let d22 := poly10ProdPowDiffR (ratReal bp.r0) 2 2
    let M' := (((M0.addMom .b2 (-w) d2).addMom .v w d22).addMom
      .beta (w * (ratReal bp.bLo + ratReal bp.bHi)) d22).addP0 (-(w * (ratReal bp.bLo * ratReal bp.bHi))) d22
    refine ⟨M', ?_, hbase_step M' ?_⟩
    · have hd2 := poly10B_sound_powDiff hr0 2 (by decide); have hd22 := poly10B_sound_prodPowDiff hr0 2 2 (by decide) (by decide)
      refine ⟨?_, h1, ?_, ?_, ?_, hDb, hCa, hY4, hY6, hDy2, hDy4, hCy5, hCy3⟩
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hp0 (Bmem_neg (Bmem_mul hw hbProd)) hd22) (fun _ => by simp only [M', MomPolys10R.addP0, MomPolys10R.addMom]; rfl)
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hBet (Bmem_mul hw hbSum) hd22) (fun _ => by simp only [M', MomPolys10R.addP0, MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hV hw hd22) (fun _ => by simp only [M', MomPolys10R.addP0, MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hB2 (Bmem_neg hw) hd2) (fun _ => by simp only [M', MomPolys10R.addP0, MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
    · simp only [M', MomPolys10R.eval_addP0, MomPolys10R.eval_addMom, d2, d22,
        evalPoly_powDiff_2, evalPoly_prodPowDiff_2_2]
      have hrow : ∀ t z, rowPolyReal bp 16 t (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) =
          S.a r z ^ 2 + t ^ 2 * S.b r z ^ 2 -
            t ^ 2 * (1 - t ^ 2) * (CB (ratReal bp.bLo) (ratReal bp.bHi) (S.d z) + S.Y z ^ 2) :=
        fun t z => by unfold rowPolyReal; simp
      simp_rw [hrow]; rw [diff_row16 S r (ratReal bp.r0) (ratReal bp.bLo) (ratReal bp.bHi)]
      simp only [SourceMoment.eval]; ring
  have h16b : Nat.beq idx 16 = false := by cases h : Nat.beq idx 16 <;> [rfl; exact absurd (Nat.eq_of_beq_eq_true h) h16]
  rw [if_neg (by rw [h16b]; decide)]
  by_cases h26 : 26 ≤ idx ∧ idx ≤ 33
  · have hcond : band (Nat.ble 26 idx) (Nat.ble idx 33) = true :=
      band_eq_true_iff.mpr ⟨Nat.ble_eq.mpr h26.1, Nat.ble_eq.mpr h26.2⟩
    rw [if_pos hcond]
    have hsp := Bmem_coupledDY2Spec hbp idx
    let z0 := (coupledDY2Real bp idx).1; let b0 := (coupledDY2Real bp idx).2.1; let v0 := (coupledDY2Real bp idx).2.2
    let Vm := (ratReal bp.vLo + ratReal bp.vHi) / 2
    let d1 := poly10PowDiffR (ratReal bp.r0) 1; let d31 := poly10ProdPowDiffR (ratReal bp.r0) 3 1
    let M' := (((((((M0.addMom .db w d1).addMom .dy2 (w * (2 * z0)) d31).addMom .y4 (w * z0 ^ 2) d31).addMom
      .v (-(w * (2 * z0 * b0 + 2 * z0 ^ 2 * Vm))) d31).addMom
      .beta (-(w * (ratReal bp.bLo + ratReal bp.bHi))) d1).addMom .beta (-(w * (2 * z0 * v0))) d31).addP0
      (w * (ratReal bp.bLo * ratReal bp.bHi)) d1).addP0 (w * (2 * z0 * (b0 * v0) + z0 ^ 2 * Vm ^ 2)) d31
    refine ⟨M', ?_, hbase_step M' ?_⟩
    · have hd1 := poly10B_sound_powDiff hr0 1 (by decide); have hd31 := poly10B_sound_prodPowDiff hr0 3 1 (by decide) (by decide)
      have hz2 := Bmem_sq hsp.1
      refine ⟨?_, h1, ?_, ?_, hB2, ?_, hCa, ?_, hY6, ?_, hDy4, hCy5, hCy3⟩
      · exact Poly10B_sound_rw
          (poly10B_sound_addScaled (poly10B_sound_addScaled hp0 (Bmem_mul hw hbProd) hd1)
            (Bmem_mul hw (Bmem_add (Bmem_mul (Bmem_scalePow2_two hsp.1) (Bmem_mul hsp.2.1 hsp.2.2)) (Bmem_mul hz2 (Bmem_sq hvm)))) hd31)
          (fun _ => by simp only [M', MomPolys10R.addP0, MomPolys10R.addMom]; rfl)
      · exact Poly10B_sound_rw
          (poly10B_sound_addScaled (poly10B_sound_addScaled hBet (Bmem_neg (Bmem_mul hw hbSum)) hd1)
            (Bmem_neg (Bmem_mul hw (Bmem_mul (Bmem_scalePow2_two hsp.1) hsp.2.2))) hd31)
          (fun _ => by simp only [M', MomPolys10R.addP0, MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
      · exact Poly10B_sound_rw
          (poly10B_sound_addScaled hV (Bmem_neg (Bmem_mul hw (Bmem_add (Bmem_mul (Bmem_scalePow2_two hsp.1) hsp.2.1)
            (Bmem_mul (Bmem_scalePow2_two hz2) hvm)))) hd31)
          (fun _ => by simp only [M', MomPolys10R.addP0, MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hDb hw hd1) (fun _ => by simp only [M', MomPolys10R.addP0, MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hY4 (Bmem_mul hw hz2) hd31) (fun _ => by simp only [M', MomPolys10R.addP0, MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hDy2 (Bmem_mul hw (Bmem_scalePow2_two hsp.1)) hd31) (fun _ => by simp only [M', MomPolys10R.addP0, MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
    · simp only [M', MomPolys10R.eval_addP0, MomPolys10R.eval_addMom, d1, d31,
        evalPoly_powDiff_1, evalPoly_prodPowDiff_3_1]
      have hrow : ∀ t z, rowPolyReal bp idx t (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) =
          S.b r z ^ 2 - t * (S.d z * S.b r z) - (1 - t) * CB (ratReal bp.bLo) (ratReal bp.bHi) (S.d z) -
          t ^ 3 * (1 - t) * (2 * z0 * (S.d z * S.Y z ^ 2 - b0 * S.Y z ^ 2 - v0 * S.d z + b0 * v0) +
            z0 ^ 2 * (S.Y z ^ 4 - 2 * Vm * S.Y z ^ 2 + Vm ^ 2)) := by
        intro t z; unfold rowPolyReal
        have hn : ∀ m, m < 26 → ¬(idx = m) := fun m hm => by omega
        have hle : ∀ m, m < 26 → ¬(idx ≤ m) := fun m hm => by omega
        simp only [hn 0 (by omega), hn 1 (by omega), hn 2 (by omega), hn 3 (by omega),
          hn 4 (by omega), hn 5 (by omega), hn 6 (by omega), hle 10 (by omega),
          hn 11 (by omega), hn 12 (by omega), hn 13 (by omega), hn 14 (by omega),
          hn 15 (by omega), hn 16 (by omega), hle 21 (by omega), hn 22 (by omega),
          hn 23 (by omega), hn 24 (by omega), hn 25 (by omega), h26.2, ↓reduceIte]
        rfl
      simp_rw [hrow]
      rw [diff_row26_33 S r (ratReal bp.r0) (ratReal bp.bLo) (ratReal bp.bHi) (ratReal bp.vLo) (ratReal bp.vHi) z0 b0 v0]
      simp only [SourceMoment.eval, Vm]; ring
  have h26b : band (Nat.ble 26 idx) (Nat.ble idx 33) = false := by
    cases h : band (Nat.ble 26 idx) (Nat.ble idx 33)
    · rfl
    · obtain ⟨a1, a2⟩ := band_eq_true_iff.mp h; exact absurd ⟨Nat.ble_eq.mp a1, Nat.ble_eq.mp a2⟩ h26
  rw [if_neg (by rw [h26b]; decide)]
  by_cases h34 : 34 ≤ idx ∧ idx ≤ 37
  · have hcond : band (Nat.ble 34 idx) (Nat.ble idx 37) = true :=
      band_eq_true_iff.mpr ⟨Nat.ble_eq.mpr h34.1, Nat.ble_eq.mpr h34.2⟩
    rw [if_pos hcond]
    have hz := Bmem_coupledCY3Z idx; have hz2 := Bmem_sq hz; have hsp3 := secPowB_sound hbp 3
    let z0 := coupledCY3Real idx
    let s3 := secSlope (ratReal bp.vLo) (ratReal bp.vHi) 3
    let i3 := secInt (ratReal bp.vLo) (ratReal bp.vHi) 3
    let d2 := poly10PowDiffR (ratReal bp.r0) 2
    let d21 := poly10ProdPowDiffR (ratReal bp.r0) 2 1
    let d51 := poly10ProdPowDiffR (ratReal bp.r0) 5 1
    let M' := ((((((M0.addMom .ca w d2).addMom .v w d21).addMom .v (w * ((3 / 2 : ℝ) * (z0 ^ 2 * s3))) d51).addMom
      .cy3 (w * (2 * z0)) d51).addMom .y4 (-(w * (2 * z0 + (9 / 4 : ℝ) * (z0 ^ 2 * ratReal bp.vLo)))) d51).addMom
      .y6 (w * ((3 / 4 : ℝ) * z0 ^ 2)) d51).addP0 (w * ((3 / 2 : ℝ) * (z0 ^ 2 * i3))) d51
    refine ⟨M', ?_, hbase_step M' ?_⟩
    · have hd2 := poly10B_sound_powDiff hr0 2 (by decide)
      have hd21 := poly10B_sound_prodPowDiff hr0 2 1 (by decide) (by decide)
      have hd51 := poly10B_sound_prodPowDiff hr0 5 1 (by decide) (by decide)
      have h32 := Bmem_rat_c 3 2 (3 / 2) (by norm_num)
      have h94 := Bmem_rat_c 9 4 (9 / 4) (by norm_num)
      have h34c := Bmem_rat_c 3 4 (3 / 4) (by norm_num)
      refine ⟨?_, h1, hBet, ?_, hB2, hDb, ?_, ?_, ?_, hDy2, hDy4, hCy5, ?_⟩
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hp0 (Bmem_mul hw (Bmem_mul h32 (Bmem_mul hz2 hsp3.2))) hd51)
          (fun _ => by simp only [M', MomPolys10R.addP0, MomPolys10R.addMom]; rfl)
      · exact Poly10B_sound_rw (poly10B_sound_addScaled (poly10B_sound_addScaled hV hw hd21) (Bmem_mul hw (Bmem_mul h32 (Bmem_mul hz2 hsp3.1))) hd51)
          (fun _ => by simp only [M', MomPolys10R.addP0, MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hCa hw hd2) (fun _ => by simp only [M', MomPolys10R.addP0, MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hY4 (Bmem_neg (Bmem_mul hw (Bmem_add (Bmem_scalePow2_two hz) (Bmem_mul h94 (Bmem_mul hz2 hbp.vLoB_ok))))) hd51)
          (fun _ => by simp only [M', MomPolys10R.addP0, MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hY6 (Bmem_mul hw (Bmem_mul h34c hz2)) hd51)
          (fun _ => by simp only [M', MomPolys10R.addP0, MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hCy3 (Bmem_mul hw (Bmem_scalePow2_two hz)) hd51)
          (fun _ => by simp only [M', MomPolys10R.addP0, MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
    · simp only [M', MomPolys10R.eval_addP0, MomPolys10R.eval_addMom, d2, d21, d51,
        evalPoly_powDiff_2, evalPoly_prodPowDiff_2_1, evalPoly_prodPowDiff_5_1]
      have hrow : ∀ t z, rowPolyReal bp idx t (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) =
          S.a r z ^ 2 - t ^ 2 * (S.c z * S.a r z) - t ^ 2 * (1 - t) * S.Y z ^ 2 -
          t ^ 5 * (1 - t) * (2 * z0 * (S.c z * S.Y z ^ 3 - S.Y z ^ 4) +
            z0 ^ 2 * ((3 / 4 : ℝ) * (S.Y z ^ 6 - 3 * ratReal bp.vLo * S.Y z ^ 4 + 2 * s3 * S.Y z ^ 2 + 2 * i3))) := by
        intro t z; unfold rowPolyReal
        have hn : ∀ m, m < 34 → ¬(idx = m) := fun m hm => by omega
        have hle : ∀ m, m < 34 → ¬(idx ≤ m) := fun m hm => by omega
        simp only [hn 0 (by omega), hn 1 (by omega), hn 2 (by omega), hn 3 (by omega),
          hn 4 (by omega), hn 5 (by omega), hn 6 (by omega), hle 10 (by omega),
          hn 11 (by omega), hn 12 (by omega), hn 13 (by omega), hn 14 (by omega),
          hn 15 (by omega), hn 16 (by omega), hle 21 (by omega), hn 22 (by omega),
          hn 23 (by omega), hn 24 (by omega), hn 25 (by omega), hle 33 (by omega), h34.2, ↓reduceIte]
        rfl
      simp_rw [hrow]
      rw [diff_row34_37 S r (ratReal bp.r0) (ratReal bp.vLo) (ratReal bp.vHi) z0]
      simp only [SourceMoment.eval, s3, i3]; ring
  have h34b : band (Nat.ble 34 idx) (Nat.ble idx 37) = false := by
    cases h : band (Nat.ble 34 idx) (Nat.ble idx 37)
    · rfl
    · obtain ⟨a1, a2⟩ := band_eq_true_iff.mp h; exact absurd ⟨Nat.ble_eq.mp a1, Nat.ble_eq.mp a2⟩ h34
  rw [if_neg (by rw [h34b]; decide)]
  by_cases h50 : idx = 50
  · subst h50; rw [if_pos (by rfl : Nat.beq 50 50 = true)]
    let Vm := (ratReal bp.vLo + ratReal bp.vHi) / 2
    let s3 := secSlope (ratReal bp.vLo) (ratReal bp.vHi) 3
    let d5 := poly10PowDiffR (ratReal bp.r0) 5
    let dk := poly10ProdPowDiffR (ratReal bp.r0) 3 2
    let dq6 := poly10AddR (poly10ScaleR 2 (poly10PowDiffR (ratReal bp.r0) 1))
                (poly10AddR (poly10ScaleR (-5) (poly10PowDiffR (ratReal bp.r0) 3)) (poly10ScaleR 3 d5))
    let M' := ((((M0.addMom .cy5 (w / 15) d5).addMom .cy3 (w * ((2 / 3 : ℝ) * Vm)) dk).addMom
      .y4 (-(w * ((1 / 6 : ℝ) * Vm))) dk).addMom .y6 (w / 30) dq6).addMom .v (w * s3) dk
    refine ⟨M', ?_, hbase_step M' ?_⟩
    · have hd5 := poly10B_sound_powDiff hr0 5 (by decide)
      have hdk := poly10B_sound_prodPowDiff hr0 3 2 (by decide) (by decide)
      have hdq6 := poly10B_sound_add (poly10B_sound_scale Bmem_two (poly10B_sound_powDiff hr0 1 (by decide)))
        (poly10B_sound_add (poly10B_sound_scale (Bmem_int_c (-5) (-5) (by norm_num)) (poly10B_sound_powDiff hr0 3 (by decide)))
          (poly10B_sound_scale Bmem_three hd5))
      refine ⟨hp0, h1, hBet, ?_, hB2, hDb, hCa, ?_, ?_, hDy2, hDy4, ?_, ?_⟩
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hV (Bmem_mul hw (secPowB_sound hbp 3).1) hdk) (fun _ => by simp only [M', MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hY4 (Bmem_neg (Bmem_mul hw (Bmem_mul (Bmem_rat_c 1 6 (1 / 6) (by norm_num)) hvm))) hdk) (fun _ => by simp only [M', MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hY6 (Bmem_div hw (Bmem_int_c 30 30 (by norm_num))) hdq6) (fun _ => by simp only [M', MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hCy5 (Bmem_div hw (Bmem_int_c 15 15 (by norm_num))) hd5) (fun _ => by simp only [M', MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hCy3 (Bmem_mul hw (Bmem_mul (Bmem_rat_c 2 3 (2 / 3) (by norm_num)) hvm)) hdk) (fun _ => by simp only [M', MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
    · simp only [M', MomPolys10R.eval_addMom, d5, dk, dq6, evalPoly_poly10AddR, evalPoly_poly10ScaleR,
        evalPoly_powDiff_1, evalPoly_powDiff_3, evalPoly_powDiff_5, evalPoly_prodPowDiff_3_2]
      have hrow : ∀ t z, rowPolyReal bp 50 t (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) =
          (1 / 15 : ℝ) * (((S.a r z - t ^ 5 * S.c z) * S.Y z ^ 5 - 10 * (t ^ 3 * (1 - t ^ 2)) * Vm * S.c z * S.Y z ^ 3 +
            (5 / 2 : ℝ) * (t ^ 3 * (1 - t ^ 2)) * Vm * S.Y z ^ 4 -
            (1 / 2 : ℝ) * t * (1 - t ^ 2) * (2 - 3 * t ^ 2) * S.Y z ^ 6) -
            15 * (t ^ 3 * (1 - t ^ 2)) * s3 * S.Y z ^ 2) := fun t z => by unfold rowPolyReal; simp; rfl
      simp_rw [hrow, ← mul_sub, E_smul]
      rw [(diff_row50_51 S r (ratReal bp.r0) (ratReal bp.vLo) (ratReal bp.vHi)).1]
      simp only [SourceMoment.eval, Vm, s3]; ring
  have h50b : Nat.beq idx 50 = false := by cases h : Nat.beq idx 50 <;> [rfl; exact absurd (Nat.eq_of_beq_eq_true h) h50]
  rw [if_neg (by rw [h50b]; decide)]
  by_cases h51 : idx = 51
  · subst h51; rw [if_pos (by rfl : Nat.beq 51 51 = true)]
    let Vm := (ratReal bp.vLo + ratReal bp.vHi) / 2
    let d5 := poly10PowDiffR (ratReal bp.r0) 5
    let dk := poly10ProdPowDiffR (ratReal bp.r0) 3 2
    let dq6 := poly10AddR (poly10ScaleR 2 (poly10PowDiffR (ratReal bp.r0) 1))
                (poly10AddR (poly10ScaleR (-5) (poly10PowDiffR (ratReal bp.r0) 3)) (poly10ScaleR 3 d5))
    let M' := ((((M0.addMom .cy5 (-(w / 15)) d5).addMom .cy3 (-(w * ((2 / 3 : ℝ) * Vm))) dk).addMom
      .y4 (w * ((1 / 6 : ℝ) * Vm)) dk).addMom .y6 (-(w / 30)) dq6).addMom .v (-(w * (3 * Vm ^ 2))) dk
    refine ⟨M', ?_, hbase_step M' ?_⟩
    · have hd5 := poly10B_sound_powDiff hr0 5 (by decide)
      have hdk := poly10B_sound_prodPowDiff hr0 3 2 (by decide) (by decide)
      have hdq6 := poly10B_sound_add (poly10B_sound_scale Bmem_two (poly10B_sound_powDiff hr0 1 (by decide)))
        (poly10B_sound_add (poly10B_sound_scale (Bmem_int_c (-5) (-5) (by norm_num)) (poly10B_sound_powDiff hr0 3 (by decide)))
          (poly10B_sound_scale Bmem_three hd5))
      refine ⟨hp0, h1, hBet, ?_, hB2, hDb, hCa, ?_, ?_, hDy2, hDy4, ?_, ?_⟩
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hV (Bmem_neg (Bmem_mul hw (Bmem_mul Bmem_three (Bmem_sq hvm)))) hdk) (fun _ => by simp only [M', MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hY4 (Bmem_mul hw (Bmem_mul (Bmem_rat_c 1 6 (1 / 6) (by norm_num)) hvm)) hdk) (fun _ => by simp only [M', MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hY6 (Bmem_neg (Bmem_div hw (Bmem_int_c 30 30 (by norm_num)))) hdq6) (fun _ => by simp only [M', MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hCy5 (Bmem_neg (Bmem_div hw (Bmem_int_c 15 15 (by norm_num)))) hd5) (fun _ => by simp only [M', MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hCy3 (Bmem_neg (Bmem_mul hw (Bmem_mul (Bmem_rat_c 2 3 (2 / 3) (by norm_num)) hvm))) hdk) (fun _ => by simp only [M', MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
    · simp only [M', MomPolys10R.eval_addMom, d5, dk, dq6, evalPoly_poly10AddR, evalPoly_poly10ScaleR,
        evalPoly_powDiff_1, evalPoly_powDiff_3, evalPoly_powDiff_5, evalPoly_prodPowDiff_3_2]
      have hrow : ∀ t z, rowPolyReal bp 51 t (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) =
          (1 / 15 : ℝ) * (-((S.a r z - t ^ 5 * S.c z) * S.Y z ^ 5 - 10 * (t ^ 3 * (1 - t ^ 2)) * Vm * S.c z * S.Y z ^ 3 +
            (5 / 2 : ℝ) * (t ^ 3 * (1 - t ^ 2)) * Vm * S.Y z ^ 4 -
            (1 / 2 : ℝ) * t * (1 - t ^ 2) * (2 - 3 * t ^ 2) * S.Y z ^ 6) +
            45 * (t ^ 3 * (1 - t ^ 2)) * Vm ^ 2 * S.Y z ^ 2) := fun t z => by unfold rowPolyReal; simp; rfl
      simp_rw [hrow, ← mul_sub, E_smul]
      rw [(diff_row50_51 S r (ratReal bp.r0) (ratReal bp.vLo) (ratReal bp.vHi)).2]
      simp only [SourceMoment.eval, Vm]; ring
  have h51b : Nat.beq idx 51 = false := by cases h : Nat.beq idx 51 <;> [rfl; exact absurd (Nat.eq_of_beq_eq_true h) h51]
  rw [if_neg (by rw [h51b]; decide)]
  by_cases h52 : idx = 52
  · subst h52; rw [if_pos (by rfl : Nat.beq 52 52 = true)]
    let Bm := (ratReal bp.bLo + ratReal bp.bHi) / 2
    let Vm := (ratReal bp.vLo + ratReal bp.vHi) / 2
    let s2 := secSlope (ratReal bp.vLo) (ratReal bp.vHi) 2
    let d4 := poly10PowDiffR (ratReal bp.r0) 4
    let dk2 := poly10ProdPowDiffR (ratReal bp.r0) 2 2
    let dhs := poly10AddR (poly10ScaleR (-4) (poly10PowDiffR (ratReal bp.r0) 2)) (poly10ScaleR 3 d4)
    let M' := (((M0.addMom .dy4 (w / 3) d4).addMom .dy2 (w * (2 * Vm)) dk2).addMom
      .y4 (w * Bm / 3) dhs).addMom .v (w * (2 * (ratReal bp.bHi * s2))) dk2
    refine ⟨M', ?_, hbase_step M' ?_⟩
    · have hd4 := poly10B_sound_powDiff hr0 4 (by decide)
      have hdk2 := poly10B_sound_prodPowDiff hr0 2 2 (by decide) (by decide)
      have hdhs := poly10B_sound_add (poly10B_sound_scale (Bmem_int_c (-4) (-4) (by norm_num)) (poly10B_sound_powDiff hr0 2 (by decide)))
        (poly10B_sound_scale Bmem_three hd4)
      refine ⟨hp0, h1, hBet, ?_, hB2, hDb, hCa, ?_, hY6, ?_, ?_, hCy5, hCy3⟩
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hV (Bmem_mul hw (Bmem_scalePow2_two (Bmem_mul hbp.bHiB_ok (secPowB_sound hbp 2).1))) hdk2) (fun _ => by simp only [M', MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hY4 (Bmem_div (Bmem_mul hw hbm) Bmem_three) hdhs) (fun _ => by simp only [M', MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hDy2 (Bmem_mul hw (Bmem_scalePow2_two hvm)) hdk2) (fun _ => by simp only [M', MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hDy4 (Bmem_div hw Bmem_three) hd4) (fun _ => by simp only [M', MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
    · simp only [M', MomPolys10R.eval_addMom, d4, dk2, dhs, evalPoly_poly10AddR, evalPoly_poly10ScaleR,
        evalPoly_powDiff_2, evalPoly_powDiff_4, evalPoly_prodPowDiff_2_2]
      have hrow : ∀ t z, rowPolyReal bp 52 t (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) =
          (1 / 3 : ℝ) * (((S.b r z - t ^ 4 * S.d z) * S.Y z ^ 4 - 6 * (t ^ 2 * (1 - t ^ 2)) * Vm * S.d z * S.Y z ^ 2 -
            Bm * ((1 - t ^ 2) * (1 - 3 * t ^ 2)) * S.Y z ^ 4) -
            6 * (t ^ 2 * (1 - t ^ 2)) * ratReal bp.bHi * s2 * S.Y z ^ 2) := fun t z => by unfold rowPolyReal; simp; rfl
      simp_rw [hrow, ← mul_sub, E_smul]
      rw [(diff_row52_53 S r (ratReal bp.r0) (ratReal bp.bLo) (ratReal bp.bHi) (ratReal bp.vLo) (ratReal bp.vHi)).1]
      simp only [SourceMoment.eval, Bm, Vm, s2]; ring
  have h52b : Nat.beq idx 52 = false := by cases h : Nat.beq idx 52 <;> [rfl; exact absurd (Nat.eq_of_beq_eq_true h) h52]
  rw [if_neg (by rw [h52b]; decide)]
  by_cases h53 : idx = 53
  · subst h53; rw [if_pos (by rfl : Nat.beq 53 53 = true)]
    let Bm := (ratReal bp.bLo + ratReal bp.bHi) / 2
    let Vm := (ratReal bp.vLo + ratReal bp.vHi) / 2
    let d4 := poly10PowDiffR (ratReal bp.r0) 4
    let dk2 := poly10ProdPowDiffR (ratReal bp.r0) 2 2
    let dhs := poly10AddR (poly10ScaleR (-4) (poly10PowDiffR (ratReal bp.r0) 2)) (poly10ScaleR 3 d4)
    let M' := (((M0.addMom .dy4 (-(w / 3)) d4).addMom .dy2 (-(w * (2 * Vm))) dk2).addMom
      .y4 (-(w * Bm / 3)) dhs).addMom .v (-(w * (4 * (ratReal bp.bLo * Vm)))) dk2
    refine ⟨M', ?_, hbase_step M' ?_⟩
    · have hd4 := poly10B_sound_powDiff hr0 4 (by decide)
      have hdk2 := poly10B_sound_prodPowDiff hr0 2 2 (by decide) (by decide)
      have hdhs := poly10B_sound_add (poly10B_sound_scale (Bmem_int_c (-4) (-4) (by norm_num)) (poly10B_sound_powDiff hr0 2 (by decide)))
        (poly10B_sound_scale Bmem_three hd4)
      refine ⟨hp0, h1, hBet, ?_, hB2, hDb, hCa, ?_, hY6, ?_, ?_, hCy5, hCy3⟩
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hV (Bmem_neg (Bmem_mul hw (Bmem_mul Bmem_four (Bmem_mul hbp.bLoB_ok hvm)))) hdk2) (fun _ => by simp only [M', MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hY4 (Bmem_neg (Bmem_div (Bmem_mul hw hbm) Bmem_three)) hdhs) (fun _ => by simp only [M', MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hDy2 (Bmem_neg (Bmem_mul hw (Bmem_scalePow2_two hvm))) hdk2) (fun _ => by simp only [M', MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hDy4 (Bmem_neg (Bmem_div hw Bmem_three)) hd4) (fun _ => by simp only [M', MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
    · simp only [M', MomPolys10R.eval_addMom, d4, dk2, dhs, evalPoly_poly10AddR, evalPoly_poly10ScaleR,
        evalPoly_powDiff_2, evalPoly_powDiff_4, evalPoly_prodPowDiff_2_2]
      have hrow : ∀ t z, rowPolyReal bp 53 t (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) =
          (1 / 3 : ℝ) * (-((S.b r z - t ^ 4 * S.d z) * S.Y z ^ 4 - 6 * (t ^ 2 * (1 - t ^ 2)) * Vm * S.d z * S.Y z ^ 2 -
            Bm * ((1 - t ^ 2) * (1 - 3 * t ^ 2)) * S.Y z ^ 4) +
            12 * (t ^ 2 * (1 - t ^ 2)) * ratReal bp.bLo * Vm * S.Y z ^ 2) := fun t z => by unfold rowPolyReal; simp; rfl
      simp_rw [hrow, ← mul_sub, E_smul]
      rw [(diff_row52_53 S r (ratReal bp.r0) (ratReal bp.bLo) (ratReal bp.bHi) (ratReal bp.vLo) (ratReal bp.vHi)).2]
      simp only [SourceMoment.eval, Bm, Vm]; ring
  have h53b : Nat.beq idx 53 = false := by cases h : Nat.beq idx 53 <;> [rfl; exact absurd (Nat.eq_of_beq_eq_true h) h53]
  rw [if_neg (by rw [h53b]; decide)]
  by_cases h58 : 58 ≤ idx ∧ idx ≤ 66
  · have hcond : band (Nat.ble 58 idx) (Nat.ble idx 66) = true :=
      band_eq_true_iff.mpr ⟨Nat.ble_eq.mpr h58.1, Nat.ble_eq.mpr h58.2⟩
    rw [if_pos hcond]
    have hzz := Bmem_chaosZ3Z5 idx; have hz32 := Bmem_sq hzz.1; have hz52 := Bmem_sq hzz.2
    have hsp3 := secPowB_sound hbp 3; have hsp5 := secPowB_sound hbp 5; have hea := Bmem_eaB hbp
    let z3 := (chaosZ3Z5Real idx).1; let z5 := (chaosZ3Z5Real idx).2
    let Vm := (ratReal bp.vLo + ratReal bp.vHi) / 2
    let s3 := secSlope (ratReal bp.vLo) (ratReal bp.vHi) 3; let i3 := secInt (ratReal bp.vLo) (ratReal bp.vHi) 3
    let s5 := secSlope (ratReal bp.vLo) (ratReal bp.vHi) 5; let i5 := secInt (ratReal bp.vLo) (ratReal bp.vHi) 5
    let d2 := poly10PowDiffR (ratReal bp.r0) 2; let d21 := poly10ProdPowDiffR (ratReal bp.r0) 2 1
    let d51 := poly10ProdPowDiffR (ratReal bp.r0) 5 1; let d73 := poly10ProdPowDiffR (ratReal bp.r0) 7 3
    let M' := (((((((((((M0.addMom .ca w d2).addMom .v w d21).addMom
      .v (w * ((3 / 2 : ℝ) * (z3 ^ 2 * s3))) d51).addMom
      .v (w * ((-30) * (z5 * s3) + 120 * (z5 ^ 2 * s5))) d73).addMom
      .cy3 (w * (2 * z3)) d51).addMom .cy3 (w * ((-20) * (z5 * Vm))) d73).addMom
      .cy5 (w * (2 * z5)) d73).addMom
      .y4 (-(w * (2 * z3 + (9 / 4 : ℝ) * (z3 ^ 2 * ratReal bp.vLo)))) d51).addMom
      .y4 (w * (5 * (z5 * Vm))) d73).addMom
      .y6 (w * ((3 / 4 : ℝ) * z3 ^ 2)) d51).addMom .y6 (w * (3 * z5)) d73).addP0
      (w * ((3 / 2 : ℝ) * (z3 ^ 2 * i3))) d51 |>.addP0
      (w * ((-30) * (z5 * i3) - 2 * z5 * eaReal bp + 120 * (z5 ^ 2 * i5))) d73
    refine ⟨M', ?_, hbase_step M' ?_⟩
    · have hd2 := poly10B_sound_powDiff hr0 2 (by decide)
      have hd21 := poly10B_sound_prodPowDiff hr0 2 1 (by decide) (by decide)
      have hd51 := poly10B_sound_prodPowDiff hr0 5 1 (by decide) (by decide)
      have hd73 := poly10B_sound_prodPowDiff hr0 7 3 (by decide) (by decide)
      have h32 := Bmem_rat_c 3 2 (3 / 2) (by norm_num)
      have h94 := Bmem_rat_c 9 4 (9 / 4) (by norm_num)
      have h34c := Bmem_rat_c 3 4 (3 / 4) (by norm_num)
      have hm30 := Bmem_int_c (-30) (-30) (by norm_num)
      have hm20 := Bmem_int_c (-20) (-20) (by norm_num)
      have h120 := Bmem_int_c 120 120 (by norm_num)
      refine ⟨?_, h1, hBet, ?_, hB2, hDb, ?_, ?_, ?_, hDy2, hDy4, ?_, ?_⟩
      · exact Poly10B_sound_rw
          (poly10B_sound_addScaled (poly10B_sound_addScaled hp0 (Bmem_mul hw (Bmem_mul h32 (Bmem_mul hz32 hsp3.2))) hd51)
            (Bmem_mul hw (Bmem_add (Bmem_sub (Bmem_mul hm30 (Bmem_mul hzz.2 hsp3.2)) (Bmem_mul (Bmem_scalePow2_two hzz.2) hea))
              (Bmem_mul h120 (Bmem_mul hz52 hsp5.2)))) hd73)
          (fun _ => by simp only [M', MomPolys10R.addP0, MomPolys10R.addMom]; rfl)
      · exact Poly10B_sound_rw
          (poly10B_sound_addScaled (poly10B_sound_addScaled (poly10B_sound_addScaled hV hw hd21)
            (Bmem_mul hw (Bmem_mul h32 (Bmem_mul hz32 hsp3.1))) hd51)
            (Bmem_mul hw (Bmem_add (Bmem_mul hm30 (Bmem_mul hzz.2 hsp3.1)) (Bmem_mul h120 (Bmem_mul hz52 hsp5.1)))) hd73)
          (fun _ => by simp only [M', MomPolys10R.addP0, MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hCa hw hd2) (fun _ => by simp only [M', MomPolys10R.addP0, MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
      · exact Poly10B_sound_rw
          (poly10B_sound_addScaled (poly10B_sound_addScaled hY4
            (Bmem_neg (Bmem_mul hw (Bmem_add (Bmem_scalePow2_two hzz.1) (Bmem_mul h94 (Bmem_mul hz32 hbp.vLoB_ok))))) hd51)
            (Bmem_mul hw (Bmem_mul Bmem_five (Bmem_mul hzz.2 hvm))) hd73)
          (fun _ => by simp only [M', MomPolys10R.addP0, MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
      · exact Poly10B_sound_rw
          (poly10B_sound_addScaled (poly10B_sound_addScaled hY6 (Bmem_mul hw (Bmem_mul h34c hz32)) hd51)
            (Bmem_mul hw (Bmem_mul Bmem_three hzz.2)) hd73)
          (fun _ => by simp only [M', MomPolys10R.addP0, MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
      · exact Poly10B_sound_rw (poly10B_sound_addScaled hCy5 (Bmem_mul hw (Bmem_scalePow2_two hzz.2)) hd73)
          (fun _ => by simp only [M', MomPolys10R.addP0, MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
      · exact Poly10B_sound_rw
          (poly10B_sound_addScaled (poly10B_sound_addScaled hCy3 (Bmem_mul hw (Bmem_scalePow2_two hzz.1)) hd51)
            (Bmem_mul hw (Bmem_mul hm20 (Bmem_mul hzz.2 hvm))) hd73)
          (fun _ => by simp only [M', MomPolys10R.addP0, MomPolys10R.addMom, ↓reduceIte, reduceCtorEq]; rfl)
    · simp only [M', MomPolys10R.eval_addP0, MomPolys10R.eval_addMom, d2, d21, d51, d73,
        evalPoly_powDiff_2, evalPoly_prodPowDiff_2_1, evalPoly_prodPowDiff_5_1, evalPoly_prodPowDiff_7_3]
      have hrow : ∀ t z, rowPolyReal bp idx t (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) =
          (S.a r z ^ 2 - t ^ 2 * (S.c z * S.a r z) - t ^ 2 * (1 - t) * S.Y z ^ 2) -
          t ^ 5 * (1 - t) * (2 * z3 * (S.c z * S.Y z ^ 3 - S.Y z ^ 4) +
            z3 ^ 2 * ((3 / 4 : ℝ) * (S.Y z ^ 6 - 3 * ratReal bp.vLo * S.Y z ^ 4 + 2 * s3 * S.Y z ^ 2 + 2 * i3))) -
          t ^ 7 * (1 - t ^ 3) * (2 * z5 * (S.c z * S.Y z ^ 5 - 10 * Vm * S.c z * S.Y z ^ 3 +
            (5 / 2 : ℝ) * Vm * S.Y z ^ 4 + (3 / 2 : ℝ) * S.Y z ^ 6 - 15 * (s3 * S.Y z ^ 2 + i3) - eaReal bp) +
            z5 ^ 2 * (120 * (s5 * S.Y z ^ 2 + i5))) := by
        intro t z; unfold rowPolyReal
        have hn : ∀ m, m < 58 → ¬(idx = m) := fun m hm => by omega
        have hle : ∀ m, m < 58 → ¬(idx ≤ m) := fun m hm => by omega
        have hlt40 : ¬(idx < 40) := by omega
        simp only [hn 0 (by omega), hn 1 (by omega), hn 2 (by omega), hn 3 (by omega),
          hn 4 (by omega), hn 5 (by omega), hn 6 (by omega), hle 10 (by omega),
          hn 11 (by omega), hn 12 (by omega), hn 13 (by omega), hn 14 (by omega),
          hn 15 (by omega), hn 16 (by omega), hle 21 (by omega), hn 22 (by omega),
          hn 23 (by omega), hn 24 (by omega), hn 25 (by omega), hle 33 (by omega),
          hle 37 (by omega), hlt40, hle 49 (by omega), hn 50 (by omega), hn 51 (by omega),
          hn 52 (by omega), hn 53 (by omega), hn 54 (by omega), hle 57 (by omega), h58.2, ↓reduceIte]
        rfl
      simp_rw [hrow]
      unfold eaReal
      rw [diff_row58_66 S r (ratReal bp.r0) (ratReal bp.bHi) (ratReal bp.vLo) (ratReal bp.vHi) (cap3Real bp) z3 z5]
      simp only [SourceMoment.eval, Vm, s3, i3, s5, i5]; ring
  have h58b : band (Nat.ble 58 idx) (Nat.ble idx 66) = false := by
    cases h : band (Nat.ble 58 idx) (Nat.ble idx 66)
    · rfl
    · obtain ⟨a1, a2⟩ := band_eq_true_iff.mp h; exact absurd ⟨Nat.ble_eq.mp a1, Nat.ble_eq.mp a2⟩ h58
  rw [if_neg (by rw [h58b]; decide)]
  refine ⟨M0, ⟨hp0, h1, hBet, hV, hB2, hDb, hCa, hY4, hY6, hDy2, hDy4, hCy5, hCy3⟩, hbase_step M0 ?_⟩
  have hzero : ∀ z, rowPolyReal bp idx (ratReal bp.r0) (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) -
      rowPolyReal bp idx r (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) = 0 := fun z => by
    rw [rowPolyReal_r_indep bp r (ratReal bp.r0) _ _ _ _ _ h710 h11 h12 h13 h14 h15 h16 h26 h34 h50 h51 h52 h53 h58, sub_self]
  simp_rw [hzero]; rw [E_const]; ring

end YuQ9.Cert.Base97Sound


