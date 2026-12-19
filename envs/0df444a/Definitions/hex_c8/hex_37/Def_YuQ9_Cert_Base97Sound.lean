-- Prove2me | Definitions.hex_c8.hex_37.Def_YuQ9_Cert_Base97Sound
-- name    : YuQ9_Cert_Base97Sound
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T12:42:44.932597+00:00
-- url     : https://prove2.me/theorems/c83764ea-21dd-5d20-bcb2-8ee0bc99c663
-- title:
--   YuQ9.Cert.Base97Sound: verbatim lift of upstream YuQ9/Cert/Base97Sound.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Cert/Base97Sound.lean (0 bytes) into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and Mathlib module imports are kept as they are; the body is otherwise byte-identical to upstream: 25 public constants, 21 private. Absolute-value bars are left exactly as upstream wrote them, because no module in this card's import closure defines its own abs - the notation resolves to Mathlib's abs on a linear ordered additive commutative group, as it does upstream. Verified against the 1948-card live universe: zero constant-vs-constant collisions. Part of the YuQ9/Headline downstream lane.

import Definitions.hex_a3.hex_31.Def_YuQ9_Cert_Base97SoundPoly
import Definitions.hex_99.hex_1d.Def_YuQ9_E805a_lite
import Definitions.hex_af.hex_54.Def_YuQ9_E805b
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
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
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
# `YuQ9.Cert.Base97Sound`: Master Soundness Bridge for Base97 / HC / RHC / Tail Dual Certificates

Re-exports all soundness theorems from `Base97SoundTails`, `Base97SoundExcl`, `Base97SoundRows`,
`Base97SoundRowsEval`, and `Base97SoundPoly`, and proves:
1. Soundness of `foldEqs10B`, `foldRows10B`, `computeMomBoundsB`, `checkBern10Neg`,
   `evalDualExpectGap`, and `evalDualExpectGapSimple`.
2. Soundness of the combined non-Fourier box exclusion `exclAnyOK_sound`.
3. **Master Dual Leaf Soundness Theorems**:
   - `sectionLeafDual_strict_neg` & `sectionLeafDual_strict_neg_simple` (on any `SectionLaw ι`)
   - `leafDual_strict_neg` & `leafDual_strict_neg_simple` (directly on balanced monotone Boolean
     `g : (Fin N → Bool) → ℝ`, concluding `expect (fun x => F9 (noiseOp r g x)) < F9 r` strictly!)
   Accepts arbitrary finite lists of proved reflection-invariant auxiliary cuts (Fourier, Lorenz,
   EP3, Weven, LowBeta) without circular imports.
4. Fast `< 1s` `decide +kernel` smoke tests.
-/

set_option autoImplicit false

namespace YuQ9.Cert.Base97Sound

open YuHalf.Cert YuQ9.Cert.Base97Eval QStab YuQ9.Base97 YuQ9.Base97.Rows YuQ9.Base97.BernsteinUr

private lemma Bmem_int_c' (n : ℤ) (x : ℝ) (hx : (n : ℝ) = x) : Bmem (B.ofInt n) x := by
  have h := Bmem_ofInt n; rwa [hx] at h

/-! ## 1. `foldEqs10B`, `foldRows10B`, `computeMomBoundsB` & `checkBern10Neg` Soundness -/

private lemma foldEqs10B_cons_false (bp : BoxParams) (j : ℕ) (q : RatPair)
    (rest : List (ℕ × RatPair)) (acc : MomPolys10B) (h : band (Nat.ble j 4) (qValid q) = false) :
    foldEqs10B bp ((j, q) :: rest) acc = (false, acc) := by
  conv_lhs => unfold foldEqs10B
  dsimp only; rw [h]; rfl

private lemma foldEqs10B_cons_true (bp : BoxParams) (j : ℕ) (q : RatPair)
    (rest : List (ℕ × RatPair)) (acc : MomPolys10B) (h : band (Nat.ble j 4) (qValid q) = true) :
    foldEqs10B bp ((j, q) :: rest) acc = foldEqs10B bp rest (addEqContrib10B bp acc j (qToB q)) := by
  conv_lhs => unfold foldEqs10B
  dsimp only; rw [h]; rfl

private lemma foldRows10B_cons_false (bp : BoxParams) (idx : ℕ) (q : RatPair)
    (rest : List (ℕ × RatPair)) (acc : MomPolys10B) (h : band (isRowAllowed bp idx) (qLe (0, 1) q) = false) :
    foldRows10B bp ((idx, q) :: rest) acc = (false, acc) := by
  conv_lhs => unfold foldRows10B
  dsimp only; rw [h]; rfl

private lemma foldRows10B_cons_true (bp : BoxParams) (idx : ℕ) (q : RatPair)
    (rest : List (ℕ × RatPair)) (acc : MomPolys10B) (h : band (isRowAllowed bp idx) (qLe (0, 1) q) = true) :
    foldRows10B bp ((idx, q) :: rest) acc = foldRows10B bp rest (addRowContrib10B bp acc idx (qToB q)) := by
  conv_lhs => unfold foldRows10B
  dsimp only; rw [h]; rfl

/-- Soundness of `foldEqs10B` (both `.ok` propagation and expectation identity). -/
lemma foldEqs10B_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) {bp : BoxParams} {r : ℝ} (hbp : bp.Sound r S.β S.v) :
    ∀ (eqs : List (ℕ × RatPair)) (acc : MomPolys10B) (M : MomPolys10R),
      acc.Sound M →
      (foldEqs10B bp eqs acc).1 = true →
      ((foldEqs10B bp eqs acc).2.p0.c0.ok = true → acc.p0.c0.ok = true) ∧
      ∃ M' : MomPolys10R, (foldEqs10B bp eqs acc).2.Sound M' ∧
        E (fun z => evalEqListReal eqs (ratReal bp.r0) (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) =
          M'.eval S r - M.eval S r
  | [], acc, M, hM, _ => ⟨id, M, hM, by simp [evalEqListReal, E_const]⟩
  | (j, q) :: rest, acc, M, hM, hok => by
    cases hokJ : band (Nat.ble j 4) (qValid q)
    · rw [foldEqs10B_cons_false _ _ _ _ _ hokJ] at hok; cases hok
    · rw [foldEqs10B_cons_true _ _ _ _ _ hokJ] at hok ⊢
      obtain ⟨hj_b, _⟩ := band_eq_true_iff.mp hokJ
      have hj : j ≤ 4 := Nat.ble_eq.mp hj_b
      obtain ⟨M1, hM1, hE1⟩ := addEqContrib10B_sound S hbp hj (Bmem_qToB q) hM
      obtain ⟨hok_rest, M2, hM2, hE2⟩ := foldEqs10B_sound S hbp rest _ M1 hM1 hok
      refine ⟨fun hc0 => addEqContrib10B_p0_c0_ok hj (hok_rest hc0), M2, hM2, ?_⟩
      have hcons : (fun z => evalEqListReal ((j, q) :: rest) (ratReal bp.r0) (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) =
          fun z => ratReal q * eqPolyReal (ratReal bp.r0) (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) j +
            evalEqListReal rest (ratReal bp.r0) (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) :=
        funext fun z => by simp [evalEqListReal]
      rw [hcons, E_add, E_smul, hE1, hE2]; ring

/-- Soundness of `foldRows10B` (automatic `dom76` propagation + expectation upper bound). -/
lemma foldRows10B_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) {bp : BoxParams} {r : ℝ} (hbp : bp.Sound r S.β S.v) :
    ∀ (lam : List (ℕ × RatPair)) (acc : MomPolys10B) (M : MomPolys10R),
      acc.Sound M →
      (foldRows10B bp lam acc).1 = true →
      (foldRows10B bp lam acc).2.p0.c0.ok = true →
      acc.p0.c0.ok = true ∧
      ∃ M' : MomPolys10R, (foldRows10B bp lam acc).2.Sound M' ∧
        E (fun z => evalRowListReal bp lam (ratReal bp.r0) (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) ≤
          M'.eval S r - M.eval S r
  | [], acc, M, hM, _, hc0 => ⟨hc0, M, hM, by simp [evalRowListReal, E_const]⟩
  | (idx, q) :: rest, acc, M, hM, hok, hc0 => by
    cases hokR : band (isRowAllowed bp idx) (qLe (0, 1) q)
    · rw [foldRows10B_cons_false _ _ _ _ _ hokR] at hok; cases hok
    · rw [foldRows10B_cons_true _ _ _ _ _ hokR] at hok hc0 ⊢
      obtain ⟨hallow, hqle⟩ := band_eq_true_iff.mp hokR
      have hw_nn : 0 ≤ ratReal q := by
        have h := (qLe_sound hqle).2.2
        rw [show ratReal (0, 1) = 0 by unfold ratReal; norm_num] at h; exact h
      have hacc1_ok : (addRowContrib10B bp acc idx (qToB q)).p0.c0.ok = true := by
        have hprop : ∀ (l : List (ℕ × RatPair)) (a : MomPolys10B),
            (foldRows10B bp l a).1 = true → (foldRows10B bp l a).2.p0.c0.ok = true → a.p0.c0.ok = true := by
          intro l
          induction l with
          | nil => intro a _ h; exact h
          | cons hd tl ih =>
            intro a h1 h2
            rcases hd with ⟨i', q'⟩
            cases hr : band (isRowAllowed bp i') (qLe (0, 1) q')
            · rw [foldRows10B_cons_false _ _ _ _ _ hr] at h1; cases h1
            · rw [foldRows10B_cons_true _ _ _ _ _ hr] at h1 h2
              exact (addRowContrib10B_p0_c0_ok (band_eq_true_iff.mp hr).1 (ih _ h1 h2)).1
        exact hprop rest _ hok hc0
      obtain ⟨hacc0_ok, hrhs_ok⟩ := addRowContrib10B_p0_c0_ok hallow hacc1_ok
      have hdom76 : 76 ≤ idx → idx ≤ 96 → ratReal bp.bHi ^ 2 < rowWMinReal bp :=
        fun h76 h96 => evalRowRhsPoly10_dom76 hbp hallow h76 h96 hrhs_ok
      obtain ⟨M1, hM1, hE1⟩ := addRowContrib10B_sound S hbp hallow hw_nn (Bmem_qToB q) hdom76 hM
      obtain ⟨_, M2, hM2, hE2⟩ := foldRows10B_sound S hbp rest _ M1 hM1 hok hc0
      refine ⟨hacc0_ok, M2, hM2, ?_⟩
      have hcons : (fun z => evalRowListReal bp ((idx, q) :: rest) (ratReal bp.r0) (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) =
          fun z => ratReal q * rowPolyReal bp idx (ratReal bp.r0) (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) +
            evalRowListReal bp rest (ratReal bp.r0) (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) :=
        funext fun z => by simp [evalRowListReal]
      rw [hcons, E_add, E_smul]; linarith

/-- Soundness of `computeMomBoundsB` against `BernsteinUr.SourceMoment.{loBound, hiBound}`. -/
lemma computeMomBoundsB_sound {bp : BoxParams} {r β v : ℝ} (hbp : bp.Sound r β v) :
    let mb := computeMomBoundsB bp
    let L := SourceMoment.loBound (ratReal bp.rLo) (ratReal bp.bLo) (ratReal bp.bHi)
      (ratReal bp.vLo) (ratReal bp.vHi) (cap3Real bp) (err3Real bp) (cap5Real bp)
    let U := SourceMoment.hiBound (ratReal bp.rHi) (ratReal bp.bLo) (ratReal bp.bHi)
      (ratReal bp.vHi) (cap3Real bp) (err3Real bp) (d2capReal bp) (d4capReal bp) (cap5Real bp)
    Bmem mb.loBet (L .beta) ∧ Bmem mb.hiBet (U .beta) ∧
    Bmem mb.loV   (L .v)    ∧ Bmem mb.hiV   (U .v)    ∧
    Bmem mb.loB2  (L .b2)   ∧ Bmem mb.hiB2  (U .b2)   ∧
    Bmem mb.loDb  (L .db)   ∧ Bmem mb.hiDb  (U .db)   ∧
    Bmem mb.loCa  (L .ca)   ∧ Bmem mb.hiCa  (U .ca)   ∧
    Bmem mb.loY4  (L .y4)   ∧ Bmem mb.hiY4  (U .y4)   ∧
    Bmem mb.loY6  (L .y6)   ∧ Bmem mb.hiY6  (U .y6)   ∧
    Bmem mb.loDy2 (L .dy2)  ∧ Bmem mb.hiDy2 (U .dy2)  ∧
    Bmem mb.loDy4 (L .dy4)  ∧ Bmem mb.hiDy4 (U .dy4)  ∧
    Bmem mb.loCy5 (L .cy5)  ∧ Bmem mb.hiCy5 (U .cy5)  ∧
    Bmem mb.loCy3 (L .cy3)  ∧ Bmem mb.hiCy3 (U .cy3) := by
  have hbLo2 := Bmem_sq hbp.bLoB_ok; have hbHi2 := Bmem_sq hbp.bHiB_ok
  have hvLo2 := Bmem_sq hbp.vLoB_ok; have hvHi2 := Bmem_sq hbp.vHiB_ok
  have hvLo3 := Bmem_powNat hbp.vLoB_ok 3; have hvHi3 := Bmem_powNat hbp.vHiB_ok 3
  have hvt := Bmem_min hbp.vHiB_ok (Bmem_sub Bmem_one hbp.bLoB_ok)
  have hc3 := Bmem_cap3B hbp; have he3 := Bmem_err3B hbp
  have hd2 := Bmem_d2capB hbp; have hd4 := Bmem_d4capB hbp; have hc5 := Bmem_cap5B hbp
  have hm4lo : Bmem (B.max (B.sq bp.vLoB) (B.sub (B.mul B.three (B.sq bp.vLoB)) (B.scalePow2 (B.mul (B.sq bp.bHiB) bp.vHiB) 1)))
      (max (ratReal bp.vLo ^ 2) (3 * ratReal bp.vLo ^ 2 - 2 * ratReal bp.bHi ^ 2 * ratReal bp.vHi)) := by
    have h := Bmem_max hvLo2 (Bmem_sub (Bmem_mul Bmem_three hvLo2) (Bmem_scalePow2_two (Bmem_mul hbHi2 hbp.vHiB_ok)))
    rw [show 2 * (ratReal bp.bHi ^ 2 * ratReal bp.vHi) = 2 * ratReal bp.bHi ^ 2 * ratReal bp.vHi by ring] at h
    exact h
  have hloY6 : Bmem (B.max (B.powNat bp.vLoB 3)
      (B.sub (B.mul (B.ofInt 15) (B.powNat bp.vLoB 3)) (B.mul (B.ofInt 30) (B.mul (B.sq bp.bHiB) (B.sq bp.vHiB)))))
      (max (ratReal bp.vLo ^ 3) (15 * ratReal bp.vLo ^ 3 - 30 * ratReal bp.bHi ^ 2 * ratReal bp.vHi ^ 2)) := by
    have h := Bmem_max hvLo3 (Bmem_sub (Bmem_mul (Bmem_int_c' 15 15 (by norm_num)) hvLo3)
      (Bmem_mul (Bmem_int_c' 30 30 (by norm_num)) (Bmem_mul hbHi2 hvHi2)))
    rw [show 30 * (ratReal bp.bHi ^ 2 * ratReal bp.vHi ^ 2) = 30 * ratReal bp.bHi ^ 2 * ratReal bp.vHi ^ 2 by ring] at h
    exact h
  exact ⟨hbp.bLoB_ok, hbp.bHiB_ok, hbp.vLoB_ok, hbp.vHiB_ok,
    hbLo2, Bmem_add hbHi2 (Bmem_mul (Bmem_mul (Bmem_sq hbp.rHiB_ok) hbp.bHiB_ok) (Bmem_sub Bmem_one hbp.bHiB_ok)),
    hbLo2, Bmem_add hbHi2 (Bmem_mul (Bmem_mul hbp.rHiB_ok hbp.bHiB_ok) (Bmem_sub Bmem_one hbp.bHiB_ok)),
    Bmem_mul hbp.rLoB_ok hbp.vLoB_ok,
    Bmem_add (Bmem_mul hbp.rHiB_ok hvt) (Bmem_mul (Bmem_sq hbp.rHiB_ok) (Bmem_sub (Bmem_sub Bmem_one hbp.bLoB_ok) hvt)),
    hm4lo, Bmem_mul Bmem_three hvHi2,
    hloY6, Bmem_mul (Bmem_int_c' 15 15 (by norm_num)) hvHi3,
    Bmem_zero, hd2, Bmem_zero, hd4, Bmem_neg hc5, hc5,
    Bmem_max (Bmem_neg hc3) (Bmem_sub hm4lo he3),
    Bmem_min hc3 (Bmem_add (Bmem_mul Bmem_three hvHi2) he3)⟩

/-- Soundness of `checkBern10Neg`: yields strict `< 0` on every degree-10 Bernstein slot! -/
lemma checkBern10Neg_sound {bp : BoxParams} {r β v : ℝ} {mp : MomPolys10B} {M : MomPolys10R}
    (hbp : bp.Sound r β v) (hM : mp.Sound M) (hchk : checkBern10Neg bp mp = true) :
    ∀ i : Fin 11,
      bernCoeff 10 (ratReal bp.rLo) (ratReal bp.rHi) M.c0 i +
        ∑ m : SourceMoment,
          max (bernCoeff 10 (ratReal bp.rLo) (ratReal bp.rHi) (M.cm m) i *
                SourceMoment.loBound (ratReal bp.rLo) (ratReal bp.bLo) (ratReal bp.bHi)
                  (ratReal bp.vLo) (ratReal bp.vHi) (cap3Real bp) (err3Real bp) (cap5Real bp) m)
              (bernCoeff 10 (ratReal bp.rLo) (ratReal bp.rHi) (M.cm m) i *
                SourceMoment.hiBound (ratReal bp.rHi) (ratReal bp.bLo) (ratReal bp.bHi)
                  (ratReal bp.vHi) (cap3Real bp) (err3Real bp) (d2capReal bp) (d4capReal bp) (cap5Real bp) m) < 0 := by
  rcases hM with ⟨hp0, h1, hBet, hV, hB2, hDb, hCa, hY4, hY6, hDy2, hDy4, hCy5, hCy3⟩
  have hmb := computeMomBoundsB_sound hbp
  rcases hmb with ⟨hloBet, hhiBet, hloV, hhiV, hloB2, hhiB2, hloDb, hhiDb, hloCa, hhiCa,
    hloY4, hhiY4, hloY6, hhiY6, hloDy2, hhiDy2, hloDy4, hhiDy4, hloCy5, hhiCy5, hloCy3, hhiCy3⟩
  have hb0   := bernCoeff10B_sound hbp.rLoB_ok hbp.rHiB_ok hp0
  have hbBet := bernCoeff10B_sound hbp.rLoB_ok hbp.rHiB_ok hBet
  have hbV   := bernCoeff10B_sound hbp.rLoB_ok hbp.rHiB_ok hV
  have hbB2  := bernCoeff10B_sound hbp.rLoB_ok hbp.rHiB_ok hB2
  have hbDb  := bernCoeff10B_sound hbp.rLoB_ok hbp.rHiB_ok hDb
  have hbCa  := bernCoeff10B_sound hbp.rLoB_ok hbp.rHiB_ok hCa
  have hbY4  := bernCoeff10B_sound hbp.rLoB_ok hbp.rHiB_ok hY4
  have hbY6  := bernCoeff10B_sound hbp.rLoB_ok hbp.rHiB_ok hY6
  have hbDy2 := bernCoeff10B_sound hbp.rLoB_ok hbp.rHiB_ok hDy2
  have hbDy4 := bernCoeff10B_sound hbp.rLoB_ok hbp.rHiB_ok hDy4
  have hbCy5 := bernCoeff10B_sound hbp.rLoB_ok hbp.rHiB_ok hCy5
  have hbCy3 := bernCoeff10B_sound hbp.rLoB_ok hbp.rHiB_ok hCy3
  have hmt : ∀ {cB loB hiB : B} {cR loR hiR : ℝ}, Bmem cB cR → Bmem loB loR → Bmem hiB hiR →
      Bmem (momTermMax cB loB hiB) (max (cR * loR) (cR * hiR)) :=
    fun hc hlo hhi => Bmem_max (Bmem_mul hc hlo) (Bmem_mul hc hhi)
  have hneg : ∀ i : Fin 11, B.negPred
      (let mb := computeMomBoundsB bp
       B.add ((bernCoeff10B bp.rLoB bp.rHiB mp.p0).get i.1)
       (B.add (momTermMax ((bernCoeff10B bp.rLoB bp.rHiB mp.pBet).get i.1) mb.loBet mb.hiBet)
       (B.add (momTermMax ((bernCoeff10B bp.rLoB bp.rHiB mp.pV).get i.1)   mb.loV   mb.hiV)
       (B.add (momTermMax ((bernCoeff10B bp.rLoB bp.rHiB mp.pB2).get i.1)  mb.loB2  mb.hiB2)
       (B.add (momTermMax ((bernCoeff10B bp.rLoB bp.rHiB mp.pDb).get i.1)  mb.loDb  mb.hiDb)
       (B.add (momTermMax ((bernCoeff10B bp.rLoB bp.rHiB mp.pCa).get i.1)  mb.loCa  mb.hiCa)
       (B.add (momTermMax ((bernCoeff10B bp.rLoB bp.rHiB mp.pY4).get i.1)  mb.loY4  mb.hiY4)
       (B.add (momTermMax ((bernCoeff10B bp.rLoB bp.rHiB mp.pY6).get i.1)  mb.loY6  mb.hiY6)
       (B.add (momTermMax ((bernCoeff10B bp.rLoB bp.rHiB mp.pDy2).get i.1) mb.loDy2 mb.hiDy2)
       (B.add (momTermMax ((bernCoeff10B bp.rLoB bp.rHiB mp.pDy4).get i.1) mb.loDy4 mb.hiDy4)
       (B.add (momTermMax ((bernCoeff10B bp.rLoB bp.rHiB mp.pCy5).get i.1) mb.loCy5 mb.hiCy5)
              (momTermMax ((bernCoeff10B bp.rLoB bp.rHiB mp.pCy3).get i.1) mb.loCy3 mb.hiCy3)))))))))))) = true := by
    have hsplit : ∀ (slot : ℕ → B),
        band (B.negPred (slot 0))
        (band (B.negPred (slot 1))
        (band (B.negPred (slot 2))
        (band (B.negPred (slot 3))
        (band (B.negPred (slot 4))
        (band (B.negPred (slot 5))
        (band (B.negPred (slot 6))
        (band (B.negPred (slot 7))
        (band (B.negPred (slot 8))
        (band (B.negPred (slot 9))
              (B.negPred (slot 10))))))))))) = true →
        ∀ i : Fin 11, B.negPred (slot i.1) = true := by
      intro slot h
      obtain ⟨h0, h⟩ := band_eq_true_iff.mp h
      obtain ⟨h1', h⟩ := band_eq_true_iff.mp h
      obtain ⟨h2', h⟩ := band_eq_true_iff.mp h
      obtain ⟨h3', h⟩ := band_eq_true_iff.mp h
      obtain ⟨h4', h⟩ := band_eq_true_iff.mp h
      obtain ⟨h5', h⟩ := band_eq_true_iff.mp h
      obtain ⟨h6', h⟩ := band_eq_true_iff.mp h
      obtain ⟨h7', h⟩ := band_eq_true_iff.mp h
      obtain ⟨h8', h⟩ := band_eq_true_iff.mp h
      obtain ⟨h9', h10'⟩ := band_eq_true_iff.mp h
      intro i; fin_cases i
      · exact h0
      · exact h1'
      · exact h2'
      · exact h3'
      · exact h4'
      · exact h5'
      · exact h6'
      · exact h7'
      · exact h8'
      · exact h9'
      · exact h10'
    unfold checkBern10Neg at hchk
    exact hsplit (fun k =>
      let mb := computeMomBoundsB bp
      B.add ((bernCoeff10B bp.rLoB bp.rHiB mp.p0).get k)
      (B.add (momTermMax ((bernCoeff10B bp.rLoB bp.rHiB mp.pBet).get k) mb.loBet mb.hiBet)
      (B.add (momTermMax ((bernCoeff10B bp.rLoB bp.rHiB mp.pV).get k)   mb.loV   mb.hiV)
      (B.add (momTermMax ((bernCoeff10B bp.rLoB bp.rHiB mp.pB2).get k)  mb.loB2  mb.hiB2)
      (B.add (momTermMax ((bernCoeff10B bp.rLoB bp.rHiB mp.pDb).get k)  mb.loDb  mb.hiDb)
      (B.add (momTermMax ((bernCoeff10B bp.rLoB bp.rHiB mp.pCa).get k)  mb.loCa  mb.hiCa)
      (B.add (momTermMax ((bernCoeff10B bp.rLoB bp.rHiB mp.pY4).get k)  mb.loY4  mb.hiY4)
      (B.add (momTermMax ((bernCoeff10B bp.rLoB bp.rHiB mp.pY6).get k)  mb.loY6  mb.hiY6)
      (B.add (momTermMax ((bernCoeff10B bp.rLoB bp.rHiB mp.pDy2).get k) mb.loDy2 mb.hiDy2)
      (B.add (momTermMax ((bernCoeff10B bp.rLoB bp.rHiB mp.pDy4).get k) mb.loDy4 mb.hiDy4)
      (B.add (momTermMax ((bernCoeff10B bp.rLoB bp.rHiB mp.pCy5).get k) mb.loCy5 mb.hiCy5)
             (momTermMax ((bernCoeff10B bp.rLoB bp.rHiB mp.pCy3).get k) mb.loCy3 mb.hiCy3)))))))))))) hchk
  intro i
  have hslot := Bmem_add (hb0 i)
    (Bmem_add (hmt (hbBet i) hloBet hhiBet)
    (Bmem_add (hmt (hbV i)   hloV   hhiV)
    (Bmem_add (hmt (hbB2 i)  hloB2  hhiB2)
    (Bmem_add (hmt (hbDb i)  hloDb  hhiDb)
    (Bmem_add (hmt (hbCa i)  hloCa  hhiCa)
    (Bmem_add (hmt (hbY4 i)  hloY4  hhiY4)
    (Bmem_add (hmt (hbY6 i)  hloY6  hhiY6)
    (Bmem_add (hmt (hbDy2 i) hloDy2 hhiDy2)
    (Bmem_add (hmt (hbDy4 i) hloDy4 hhiDy4)
    (Bmem_add (hmt (hbCy5 i) hloCy5 hhiCy5)
              (hmt (hbCy3 i) hloCy3 hhiCy3)))))))))))
  have hlt := B.negPred_sound (hneg i) hslot
  have hone : bernCoeff 10 (ratReal bp.rLo) (ratReal bp.rHi) (M.cm .one) i = 0 := by
    rw [h1]; unfold bernCoeff affineShiftPoly poly10ZeroR; simp
  have hsum : (∑ m : SourceMoment,
      max (bernCoeff 10 (ratReal bp.rLo) (ratReal bp.rHi) (M.cm m) i *
            SourceMoment.loBound (ratReal bp.rLo) (ratReal bp.bLo) (ratReal bp.bHi)
              (ratReal bp.vLo) (ratReal bp.vHi) (cap3Real bp) (err3Real bp) (cap5Real bp) m)
          (bernCoeff 10 (ratReal bp.rLo) (ratReal bp.rHi) (M.cm m) i *
            SourceMoment.hiBound (ratReal bp.rHi) (ratReal bp.bLo) (ratReal bp.bHi)
              (ratReal bp.vHi) (cap3Real bp) (err3Real bp) (d2capReal bp) (d4capReal bp) (cap5Real bp) m)) =
      max (bernCoeff 10 (ratReal bp.rLo) (ratReal bp.rHi) (M.cm .beta) i * SourceMoment.loBound (ratReal bp.rLo) (ratReal bp.bLo) (ratReal bp.bHi) (ratReal bp.vLo) (ratReal bp.vHi) (cap3Real bp) (err3Real bp) (cap5Real bp) .beta)
          (bernCoeff 10 (ratReal bp.rLo) (ratReal bp.rHi) (M.cm .beta) i * SourceMoment.hiBound (ratReal bp.rHi) (ratReal bp.bLo) (ratReal bp.bHi) (ratReal bp.vHi) (cap3Real bp) (err3Real bp) (d2capReal bp) (d4capReal bp) (cap5Real bp) .beta) +
      (max (bernCoeff 10 (ratReal bp.rLo) (ratReal bp.rHi) (M.cm .v) i * SourceMoment.loBound (ratReal bp.rLo) (ratReal bp.bLo) (ratReal bp.bHi) (ratReal bp.vLo) (ratReal bp.vHi) (cap3Real bp) (err3Real bp) (cap5Real bp) .v)
          (bernCoeff 10 (ratReal bp.rLo) (ratReal bp.rHi) (M.cm .v) i * SourceMoment.hiBound (ratReal bp.rHi) (ratReal bp.bLo) (ratReal bp.bHi) (ratReal bp.vHi) (cap3Real bp) (err3Real bp) (d2capReal bp) (d4capReal bp) (cap5Real bp) .v) +
      (max (bernCoeff 10 (ratReal bp.rLo) (ratReal bp.rHi) (M.cm .b2) i * SourceMoment.loBound (ratReal bp.rLo) (ratReal bp.bLo) (ratReal bp.bHi) (ratReal bp.vLo) (ratReal bp.vHi) (cap3Real bp) (err3Real bp) (cap5Real bp) .b2)
          (bernCoeff 10 (ratReal bp.rLo) (ratReal bp.rHi) (M.cm .b2) i * SourceMoment.hiBound (ratReal bp.rHi) (ratReal bp.bLo) (ratReal bp.bHi) (ratReal bp.vHi) (cap3Real bp) (err3Real bp) (d2capReal bp) (d4capReal bp) (cap5Real bp) .b2) +
      (max (bernCoeff 10 (ratReal bp.rLo) (ratReal bp.rHi) (M.cm .db) i * SourceMoment.loBound (ratReal bp.rLo) (ratReal bp.bLo) (ratReal bp.bHi) (ratReal bp.vLo) (ratReal bp.vHi) (cap3Real bp) (err3Real bp) (cap5Real bp) .db)
          (bernCoeff 10 (ratReal bp.rLo) (ratReal bp.rHi) (M.cm .db) i * SourceMoment.hiBound (ratReal bp.rHi) (ratReal bp.bLo) (ratReal bp.bHi) (ratReal bp.vHi) (cap3Real bp) (err3Real bp) (d2capReal bp) (d4capReal bp) (cap5Real bp) .db) +
      (max (bernCoeff 10 (ratReal bp.rLo) (ratReal bp.rHi) (M.cm .ca) i * SourceMoment.loBound (ratReal bp.rLo) (ratReal bp.bLo) (ratReal bp.bHi) (ratReal bp.vLo) (ratReal bp.vHi) (cap3Real bp) (err3Real bp) (cap5Real bp) .ca)
          (bernCoeff 10 (ratReal bp.rLo) (ratReal bp.rHi) (M.cm .ca) i * SourceMoment.hiBound (ratReal bp.rHi) (ratReal bp.bLo) (ratReal bp.bHi) (ratReal bp.vHi) (cap3Real bp) (err3Real bp) (d2capReal bp) (d4capReal bp) (cap5Real bp) .ca) +
      (max (bernCoeff 10 (ratReal bp.rLo) (ratReal bp.rHi) (M.cm .y4) i * SourceMoment.loBound (ratReal bp.rLo) (ratReal bp.bLo) (ratReal bp.bHi) (ratReal bp.vLo) (ratReal bp.vHi) (cap3Real bp) (err3Real bp) (cap5Real bp) .y4)
          (bernCoeff 10 (ratReal bp.rLo) (ratReal bp.rHi) (M.cm .y4) i * SourceMoment.hiBound (ratReal bp.rHi) (ratReal bp.bLo) (ratReal bp.bHi) (ratReal bp.vHi) (cap3Real bp) (err3Real bp) (d2capReal bp) (d4capReal bp) (cap5Real bp) .y4) +
      (max (bernCoeff 10 (ratReal bp.rLo) (ratReal bp.rHi) (M.cm .y6) i * SourceMoment.loBound (ratReal bp.rLo) (ratReal bp.bLo) (ratReal bp.bHi) (ratReal bp.vLo) (ratReal bp.vHi) (cap3Real bp) (err3Real bp) (cap5Real bp) .y6)
          (bernCoeff 10 (ratReal bp.rLo) (ratReal bp.rHi) (M.cm .y6) i * SourceMoment.hiBound (ratReal bp.rHi) (ratReal bp.bLo) (ratReal bp.bHi) (ratReal bp.vHi) (cap3Real bp) (err3Real bp) (d2capReal bp) (d4capReal bp) (cap5Real bp) .y6) +
      (max (bernCoeff 10 (ratReal bp.rLo) (ratReal bp.rHi) (M.cm .dy2) i * SourceMoment.loBound (ratReal bp.rLo) (ratReal bp.bLo) (ratReal bp.bHi) (ratReal bp.vLo) (ratReal bp.vHi) (cap3Real bp) (err3Real bp) (cap5Real bp) .dy2)
          (bernCoeff 10 (ratReal bp.rLo) (ratReal bp.rHi) (M.cm .dy2) i * SourceMoment.hiBound (ratReal bp.rHi) (ratReal bp.bLo) (ratReal bp.bHi) (ratReal bp.vHi) (cap3Real bp) (err3Real bp) (d2capReal bp) (d4capReal bp) (cap5Real bp) .dy2) +
      (max (bernCoeff 10 (ratReal bp.rLo) (ratReal bp.rHi) (M.cm .dy4) i * SourceMoment.loBound (ratReal bp.rLo) (ratReal bp.bLo) (ratReal bp.bHi) (ratReal bp.vLo) (ratReal bp.vHi) (cap3Real bp) (err3Real bp) (cap5Real bp) .dy4)
          (bernCoeff 10 (ratReal bp.rLo) (ratReal bp.rHi) (M.cm .dy4) i * SourceMoment.hiBound (ratReal bp.rHi) (ratReal bp.bLo) (ratReal bp.bHi) (ratReal bp.vHi) (cap3Real bp) (err3Real bp) (d2capReal bp) (d4capReal bp) (cap5Real bp) .dy4) +
      (max (bernCoeff 10 (ratReal bp.rLo) (ratReal bp.rHi) (M.cm .cy5) i * SourceMoment.loBound (ratReal bp.rLo) (ratReal bp.bLo) (ratReal bp.bHi) (ratReal bp.vLo) (ratReal bp.vHi) (cap3Real bp) (err3Real bp) (cap5Real bp) .cy5)
          (bernCoeff 10 (ratReal bp.rLo) (ratReal bp.rHi) (M.cm .cy5) i * SourceMoment.hiBound (ratReal bp.rHi) (ratReal bp.bLo) (ratReal bp.bHi) (ratReal bp.vHi) (cap3Real bp) (err3Real bp) (d2capReal bp) (d4capReal bp) (cap5Real bp) .cy5) +
      max (bernCoeff 10 (ratReal bp.rLo) (ratReal bp.rHi) (M.cm .cy3) i * SourceMoment.loBound (ratReal bp.rLo) (ratReal bp.bLo) (ratReal bp.bHi) (ratReal bp.vLo) (ratReal bp.vHi) (cap3Real bp) (err3Real bp) (cap5Real bp) .cy3)
          (bernCoeff 10 (ratReal bp.rLo) (ratReal bp.rHi) (M.cm .cy3) i * SourceMoment.hiBound (ratReal bp.rHi) (ratReal bp.bLo) (ratReal bp.bHi) (ratReal bp.vHi) (cap3Real bp) (err3Real bp) (d2capReal bp) (d4capReal bp) (cap5Real bp) .cy3)))))))))) := by
    have hel : (Finset.univ : Finset SourceMoment) =
        {.one, .beta, .v, .b2, .db, .ca, .y4, .y6, .dy2, .dy4, .cy5, .cy3} := rfl
    rw [hel]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      reduceCtorEq, or_self, not_false_eq_true, hone, zero_mul, max_self, zero_add]
  rw [hsum]; exact hlt

/-! ## 2. Dual Expectation Gap Soundness (`evalDualExpectGap` & `evalDualExpectGapSimple`) -/

/-- **Soundness of `evalDualExpectGap`**: proves strict dual expectation gap `< F_9(r)`
uniformly across `r ∈ [rLo, rHi]` using degree-10 Bernstein `U_{r_0} - U_r`! -/
theorem evalDualExpectGap_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) {bp : BoxParams} {r : ℝ}
    {eqs lam : List (ℕ × RatPair)} {extraRhsB : B}
    (hbp : bp.Sound r S.β S.v)
    (hgap : evalDualExpectGap bp eqs lam extraRhsB = true) :
    extraRhsB.ok = true ∧
    E (fun z => evalEqListReal eqs (ratReal bp.r0) (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) +
                evalRowListReal bp lam (ratReal bp.r0) (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) +
      extraRhsB.ubOf < YuQ9.Spec.F9 r := by
  unfold evalDualExpectGap at hgap
  have hbody := (band_eq_true_iff.mp hgap).2
  cases hfe : foldEqs10B bp eqs (MomPolys10B.init extraRhsB) with
  | mk ok1 acc1 =>
    rw [hfe] at hbody
    cases ok1
    · cases hbody
    · dsimp only at hbody
      cases hfr : foldRows10B bp lam acc1 with
      | mk ok2 acc2 =>
        rw [hfr] at hbody
        cases ok2
        · cases hbody
        · dsimp only at hbody
          have hc0_2 : acc2.p0.c0.ok = true := checkBern10Neg_p0_c0_ok hbody
          have hfe1 : (foldEqs10B bp eqs (MomPolys10B.init extraRhsB)).1 = true := by rw [hfe]
          have hfr1 : (foldRows10B bp lam acc1).1 = true := by rw [hfr]
          have hfr2 : (foldRows10B bp lam acc1).2.p0.c0.ok = true := by rw [hfr]; exact hc0_2
          let Minit : MomPolys10R := ⟨poly10AddR poly10NegF9R (poly10ConstR extraRhsB.ubOf), fun _ => poly10ZeroR⟩
          have hMinit : (MomPolys10B.init extraRhsB).Sound Minit :=
            momPolys_init_sound (fun _ => Bin_ubOf extraRhsB)
          obtain ⟨hok_eq, M1, hM1, hEeq⟩ := foldEqs10B_sound S hbp eqs _ Minit hMinit hfe1
          rw [hfe] at hM1 hok_eq
          obtain ⟨hacc1_ok, M2, hM2, hErow⟩ := foldRows10B_sound S hbp lam acc1 M1 hM1 hfr1 hfr2
          rw [hfr] at hM2
          have hinit_ok : (MomPolys10B.init extraRhsB).p0.c0.ok = true := hok_eq hacc1_ok
          have hextra_ok : extraRhsB.ok = true := (poly10B_add_c0_ok hinit_ok).2
          have hbern_lt := checkBern10Neg_sound hbp hM2 hbody
          let slotVal : Fin 11 → ℝ := fun i =>
            bernCoeff 10 (ratReal bp.rLo) (ratReal bp.rHi) M2.c0 i +
              ∑ m : SourceMoment,
                max (bernCoeff 10 (ratReal bp.rLo) (ratReal bp.rHi) (M2.cm m) i *
                      SourceMoment.loBound (ratReal bp.rLo) (ratReal bp.bLo) (ratReal bp.bHi)
                        (ratReal bp.vLo) (ratReal bp.vHi) (cap3Real bp) (err3Real bp) (cap5Real bp) m)
                    (bernCoeff 10 (ratReal bp.rLo) (ratReal bp.rHi) (M2.cm m) i *
                      SourceMoment.hiBound (ratReal bp.rHi) (ratReal bp.bLo) (ratReal bp.bHi)
                        (ratReal bp.vHi) (cap3Real bp) (err3Real bp) (d2capReal bp) (d4capReal bp) (cap5Real bp) m)
          have hne : (Finset.univ : Finset (Fin 11)).Nonempty := Finset.univ_nonempty
          obtain ⟨i_max, _, hi_max⟩ := Finset.exists_max_image Finset.univ slotVal hne
          have hM_neg : slotVal i_max < 0 := hbern_lt i_max
          have hord := BoxParams.valid_order hbp.valid
          have hmem := SourceMoment.mem_enclosure S hord.1.1 hbp.hr_lo hbp.hr_hi
            (le_trans hord.1.2.2.1 hord.1.2.2.2) hord.2.1.1 hbp.hb_lo hbp.hb_hi
            hord.2.2.1.1 hbp.hv_lo hbp.hv_hi le_rfl le_rfl le_rfl le_rfl le_rfl
          have hpoly_le := evalPoly_moment_linear_le_bern (d := 10) (M := slotVal i_max)
            hbp.hr_lo hbp.hr_hi M2.c0 M2.cm (fun m => m.eval S r)
            (SourceMoment.loBound (ratReal bp.rLo) (ratReal bp.bLo) (ratReal bp.bHi)
              (ratReal bp.vLo) (ratReal bp.vHi) (cap3Real bp) (err3Real bp) (cap5Real bp))
            (SourceMoment.hiBound (ratReal bp.rHi) (ratReal bp.bLo) (ratReal bp.bHi)
              (ratReal bp.vHi) (cap3Real bp) (err3Real bp) (d2capReal bp) (d4capReal bp) (cap5Real bp))
            hmem (fun i => hi_max i (Finset.mem_univ i))
          have hMinit_ev : Minit.eval S r = -YuQ9.Spec.F9 r + extraRhsB.ubOf := by
            unfold MomPolys10R.eval Minit
            simp only [evalPoly_poly10AddR, evalPoly_poly10NegF9R, evalPoly_poly10ConstR,
              evalPoly_poly10ZeroR, zero_mul, Finset.sum_const_zero, add_zero]
          refine ⟨hextra_ok, ?_⟩
          rw [E_add]
          have hM2_ev : M2.eval S r ≤ slotVal i_max := hpoly_le
          linarith

private lemma foldSimpleEqs_cons_false (j : ℕ) (q : RatPair) (rest : List (ℕ × RatPair)) (accB : B)
    (h : band (Nat.ble j 4) (qValid q) = false) :
    foldSimpleEqs ((j, q) :: rest) accB = (false, accB) := by
  conv_lhs => unfold foldSimpleEqs
  dsimp only; rw [h]; rfl

private lemma foldSimpleEqs_cons_true (j : ℕ) (q : RatPair) (rest : List (ℕ × RatPair)) (accB : B)
    (h : band (Nat.ble j 4) (qValid q) = true) :
    foldSimpleEqs ((j, q) :: rest) accB = foldSimpleEqs rest (bsel (Nat.beq j 0) (B.add accB (qToB q)) accB) := by
  conv_lhs => unfold foldSimpleEqs
  dsimp only; rw [h]; rfl

private lemma foldSimpleRhs_cons_false (bp : BoxParams) (idx : ℕ) (q : RatPair) (rest : List (ℕ × RatPair)) (accB : B)
    (h : band (isRowAllowed bp idx) (qLe (0, 1) q) = false) :
    foldSimpleRhs bp ((idx, q) :: rest) accB = (false, accB) := by
  conv_lhs => unfold foldSimpleRhs
  dsimp only; rw [h]; rfl

private lemma foldSimpleRhs_cons_true (bp : BoxParams) (idx : ℕ) (q : RatPair) (rest : List (ℕ × RatPair)) (accB : B)
    (h : band (isRowAllowed bp idx) (qLe (0, 1) q) = true) :
    foldSimpleRhs bp ((idx, q) :: rest) accB = foldSimpleRhs bp rest (B.add accB (B.mul (qToB q) (evalRowRhs bp idx))) := by
  conv_lhs => unfold foldSimpleRhs
  dsimp only; rw [h]; rfl

private lemma foldSimpleEqs_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) (r : ℝ) :
    ∀ (eqs : List (ℕ × RatPair)) (accB : B) (accR : ℝ),
      Bmem accB accR →
      (foldSimpleEqs eqs accB).1 = true →
      ((foldSimpleEqs eqs accB).2.ok = true → accB.ok = true) ∧
      Bmem (foldSimpleEqs eqs accB).2
        (accR + E (fun z => evalEqListReal eqs r (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)))
  | [], accB, accR, hacc, _ => ⟨id, by simp [evalEqListReal, E_const]; exact hacc⟩
  | (j, q) :: rest, accB, accR, hacc, hok => by
    cases hokJ : band (Nat.ble j 4) (qValid q)
    · rw [foldSimpleEqs_cons_false _ _ _ _ hokJ] at hok; cases hok
    · rw [foldSimpleEqs_cons_true _ _ _ _ hokJ] at hok ⊢
      have hj : j ≤ 4 := Nat.ble_eq.mp (band_eq_true_iff.mp hokJ).1
      have hEj := E_eqPolyReal S r hj
      have hcons : (fun z => evalEqListReal ((j, q) :: rest) r (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) =
          fun z => ratReal q * eqPolyReal r (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) j +
            evalEqListReal rest r (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) :=
        funext fun z => by simp [evalEqListReal]
      by_cases hj0 : j = 0
      · subst hj0
        have hbeq : Nat.beq 0 0 = true := rfl
        rw [hbeq, bsel_true] at hok ⊢
        obtain ⟨hok_r, hm_r⟩ := foldSimpleEqs_sound S r rest _ _ (Bmem_add hacc (Bmem_qToB q)) hok
        refine ⟨fun h => ((add_ok_iff _ _).mp (hok_r h)).1, ?_⟩
        rw [hcons, E_add, E_smul, hEj]; simp only [eqRhsReal, mul_one]; rw [← add_assoc]; exact hm_r
      · have hbeq : Nat.beq j 0 = false := by cases h : Nat.beq j 0 <;> [rfl; exact absurd (Nat.eq_of_beq_eq_true h) hj0]
        rw [hbeq, bsel_false] at hok ⊢
        obtain ⟨hok_r, hm_r⟩ := foldSimpleEqs_sound S r rest accB accR hacc hok
        refine ⟨hok_r, ?_⟩
        have hrhs0 : eqRhsReal j = 0 := by rcases j with _ | j' <;> [exact absurd rfl hj0; rfl]
        rw [hcons, E_add, E_smul, hEj, hrhs0, mul_zero, zero_add]; exact hm_r

private lemma foldSimpleRhs_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) {bp : BoxParams} {r : ℝ} (hbp : bp.Sound r S.β S.v) :
    ∀ (lam : List (ℕ × RatPair)) (accB : B) (accR : ℝ),
      Bmem accB accR →
      (foldSimpleRhs bp lam accB).1 = true →
      (foldSimpleRhs bp lam accB).2.ok = true →
      accB.ok = true ∧
      ∃ rhsR : ℝ, Bmem (foldSimpleRhs bp lam accB).2 (accR + rhsR) ∧
        E (fun z => evalRowListReal bp lam r (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) ≤ rhsR
  | [], accB, accR, hacc, _, hok2 => ⟨hok2, 0, by rw [add_zero]; exact hacc, by simp [evalRowListReal, E_const]⟩
  | (idx, q) :: rest, accB, accR, hacc, hok, hok2 => by
    cases hokR : band (isRowAllowed bp idx) (qLe (0, 1) q)
    · rw [foldSimpleRhs_cons_false _ _ _ _ _ hokR] at hok; cases hok
    · rw [foldSimpleRhs_cons_true _ _ _ _ _ hokR] at hok hok2 ⊢
      obtain ⟨hallow, hqle⟩ := band_eq_true_iff.mp hokR
      have hw_nn : 0 ≤ ratReal q := by
        have h := (qLe_sound hqle).2.2
        rw [show ratReal (0, 1) = 0 by unfold ratReal; norm_num] at h; exact h
      have h1 := Bmem_add hacc (Bmem_mul (Bmem_qToB q) (evalRowRhs_Bmem hbp hallow))
      obtain ⟨hacc1_ok, rhs2, hm2, hE2⟩ := foldSimpleRhs_sound S hbp rest _ _ h1 hok hok2
      obtain ⟨hacc0_ok, hmul_ok⟩ := (add_ok_iff _ _).mp hacc1_ok
      have hrhs_ok := ((mul_ok_iff _ _).mp hmul_ok).2
      have hE1 := E_rowPolyReal_le S hbp hallow (fun h76 h96 => evalRowRhsAt_dom76 hbp h76 h96 hrhs_ok)
      refine ⟨hacc0_ok, ratReal q * rowRhsReal bp idx r + rhs2, by rw [← add_assoc]; exact hm2, ?_⟩
      have hcons : (fun z => evalRowListReal bp ((idx, q) :: rest) r (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) =
          fun z => ratReal q * rowPolyReal bp idx r (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) +
            evalRowListReal bp rest r (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) :=
        funext fun z => by simp [evalRowListReal]
      rw [hcons, E_add, E_smul]
      linarith [mul_le_mul_of_nonneg_left hE1 hw_nn]

/-- **Soundness of `evalDualExpectGapSimple`** (scalar gap checker). -/
theorem evalDualExpectGapSimple_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) {bp : BoxParams} {r : ℝ}
    {eqs lam : List (ℕ × RatPair)} {extraRhsB urCorrB : B}
    (hbp : bp.Sound r S.β S.v)
    (hgap : evalDualExpectGapSimple bp eqs lam extraRhsB urCorrB = true) :
    extraRhsB.ok = true ∧ urCorrB.ok = true ∧
    E (fun z => evalEqListReal eqs r (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) +
                evalRowListReal bp lam r (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) +
      extraRhsB.ubOf + urCorrB.ubOf < YuQ9.Spec.F9 r := by
  unfold evalDualExpectGapSimple at hgap
  have hbody := (band_eq_true_iff.mp hgap).2
  cases hfe : foldSimpleEqs eqs (B.add extraRhsB urCorrB) with
  | mk ok1 acc1 =>
    rw [hfe] at hbody
    cases ok1
    · cases hbody
    · dsimp only at hbody
      cases hfr : foldSimpleRhs bp lam acc1 with
      | mk ok2 totalRhs =>
        rw [hfr] at hbody
        cases ok2
        · cases hbody
        · dsimp only at hbody
          have htot_ok : totalRhs.ok = true := B_lt_ok_left hbody
          have hinit_m : Bmem (B.add extraRhsB urCorrB) (extraRhsB.ubOf + urCorrB.ubOf) :=
            Bmem_add (fun _ => Bin_ubOf extraRhsB) (fun _ => Bin_ubOf urCorrB)
          have hfe1 : (foldSimpleEqs eqs (B.add extraRhsB urCorrB)).1 = true := by rw [hfe]
          have hfr1 : (foldSimpleRhs bp lam acc1).1 = true := by rw [hfr]
          have hfr2 : (foldSimpleRhs bp lam acc1).2.ok = true := by rw [hfr]; exact htot_ok
          obtain ⟨hok_eq, hm_eq⟩ := foldSimpleEqs_sound S r eqs _ _ hinit_m hfe1
          rw [hfe] at hok_eq hm_eq
          obtain ⟨hacc1_ok, rhsR, hm_tot, hErow⟩ := foldSimpleRhs_sound S hbp lam acc1 _ hm_eq hfr1 hfr2
          rw [hfr] at hm_tot
          obtain ⟨hex_ok, hur_ok⟩ := (add_ok_iff _ _).mp (hok_eq hacc1_ok)
          have hlt := B.lt_sound hbody hm_tot (Bmem_f9Ball hbp.rLoB_ok)
          have hord := BoxParams.valid_order hbp.valid
          have hf9_mono := F9_mono_nonneg hord.1.1 hbp.hr_lo
          refine ⟨hex_ok, hur_ok, ?_⟩
          rw [E_add]; linarith

/-! ## 3. Combined Non-Fourier Box Exclusion Soundness -/

/-- Master non-Fourier exclusion soundness: if `exclAnyOK bp = true` on a box `bp`, no
`SectionLaw` can lie in `bp`! -/
theorem exclAnyOK_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) {bp : BoxParams} {r : ℝ}
    (hbp : bp.Sound r S.β S.v) (hexcl : exclAnyOK bp = true) : False := by
  unfold exclAnyOK at hexcl
  rcases bor_eq_true_iff.mp hexcl with h | h
  · exact exclW1RangeOK_sound S hbp h
  rcases bor_eq_true_iff.mp h with h | h
  · exact exclSourceParsevalOK_sound S hbp h
  rcases bor_eq_true_iff.mp h with h | h
  · exact exclIslandKhintchineOK_sound S hbp h
  rcases bor_eq_true_iff.mp h with h | h
  · exact exclRefinedOK_sound S hbp h
  exact exclStein97OK_sound S hbp h

/-! ## 4. Master Dual Leaf Soundness (`sectionLeafDual_strict_neg` & `leafDual_strict_neg`) -/

/-- Reflection invariance of `sectionObjF9`: `sectionObjF9 (-a) b r = sectionObjF9 a b r`. -/
lemma sectionObjF9_reflect (a b r : ℝ) :
    sectionObjF9 (-a) b r = sectionObjF9 a b r := by
  rw [sectionObjF9_expand, sectionObjF9_expand]; ring

/-- Reflection folding on `SectionLaw`: any reflection-invariant function `P(c, d, a, b, y)`
that is nonnegative across `(c, d) ∈ {(-1,0), (0,1), (1,0)}`, `|a| + b ≤ 1`, `0 ≤ b`, `0 ≤ y`
is nonnegative everywhere on `z : ι → Bool`! -/
theorem pointwise_nonneg_of_reflect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) {r : ℝ} (hr : |r| ≤ 1)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (hrefl : ∀ c d a b y, P (-c) d (-a) b (-y) = P c d a b y)
    (hpos : ∀ c d a b y : ℝ,
      ((c = -1 ∧ d = 0) ∨ (c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 0)) →
      |a| + b ≤ 1 → 0 ≤ b → 0 ≤ y → 0 ≤ P c d a b y) :
    ∀ z : ι → Bool, 0 ≤ P (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) := by
  intro z
  have hcd : (S.c z = -1 ∧ S.d z = 0) ∨ (S.c z = 0 ∧ S.d z = 1) ∨ (S.c z = 1 ∧ S.d z = 0) := by
    have h := S.hcd z
    rcases S.hc_vals z with hc | hc | hc <;> rw [hc] at h ⊢ <;> norm_num at h
    · exact Or.inl ⟨rfl, by linarith⟩
    · exact Or.inr (Or.inl ⟨rfl, by linarith⟩)
    · exact Or.inr (Or.inr ⟨rfl, by linarith⟩)
  have hab := S.abs_a_add_b_le_one hr z
  have hb0 := S.b_nonneg hr z
  rcases le_or_gt 0 (S.Y z) with hy | hy
  · exact hpos _ _ _ _ _ hcd hab hb0 hy
  · rw [← hrefl]
    have hcd' : (-S.c z = -1 ∧ S.d z = 0) ∨ (-S.c z = 0 ∧ S.d z = 1) ∨ (-S.c z = 1 ∧ S.d z = 0) := by
      rcases hcd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inr ⟨by linarith, h2⟩)
      · exact Or.inr (Or.inl ⟨by linarith, h2⟩)
      · exact Or.inl ⟨by linarith, h2⟩
    exact hpos _ _ _ _ _ hcd' (by rwa [abs_neg]) hb0 (by linarith)

private lemma E_auxCuts_sum_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) (r : ℝ) :
    ∀ (auxCuts : List ((ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) × ℝ)),
      (∀ cut ∈ auxCuts, E (fun z => cut.1 (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) ≤ cut.2) →
      E (fun z => (auxCuts.map fun cut => cut.1 (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)).sum) ≤
        (auxCuts.map Prod.snd).sum
  | [], _ => by simp [E_const]
  | cut :: rest, hall => by
    have h1 := hall cut (List.mem_cons_self ..)
    have h2 := E_auxCuts_sum_le S r rest (fun c hc => hall c (List.mem_cons_of_mem _ hc))
    have hsplit : (fun z => ((cut :: rest).map fun c => c.1 (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)).sum) =
        fun z => cut.1 (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) +
          (rest.map fun c => c.1 (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)).sum :=
      funext fun z => rfl
    rw [hsplit, E_add]; simp only [List.map_cons, List.sum_cons]; linarith

private lemma auxCuts_sum_reflect (auxCuts : List ((ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) × ℝ))
    (hrefl : ∀ cut ∈ auxCuts, ∀ c d a b y, cut.1 (-c) d (-a) b (-y) = cut.1 c d a b y)
    (c d a b y : ℝ) :
    (auxCuts.map fun cut => cut.1 (-c) d (-a) b (-y)).sum =
      (auxCuts.map fun cut => cut.1 c d a b y).sum := by
  congr 1; apply List.map_congr_left
  intro cut hmem; exact hrefl cut hmem c d a b y

/-- **Master Section-Level Dual Leaf Soundness Theorem (Degree-10 Bernstein `U_{r_0} - U_r`)**:
For any `SectionLaw ι` in box `bp`, any sparse equality list `eqs`, any sparse nonnegative
active-row list `lam`, and any finite list of proved reflection-invariant auxiliary cuts `auxCuts`
(Fourier / Lorenz / EP3 / Weven / LowBeta):
if pointwise nonnegativity holds on `0 ≤ y` at anchor `r₀ = bp.r0` AND
`evalDualExpectGap bp eqs lam extraRhsB = true` with `∑ rhs_k ≤ extraRhsB.ubOf`, then
`E[sectionObjF9 (S.a r z) (S.b r z) r] < F_9(r)` strictly! -/
theorem sectionLeafDual_strict_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) {bp : BoxParams} {r : ℝ}
    {eqs lam : List (ℕ × RatPair)} {extraRhsB : B}
    (auxCuts : List ((ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) × ℝ))
    (hbp : bp.Sound r S.β S.v)
    (haux_refl : ∀ cut ∈ auxCuts, ∀ c d a b y, cut.1 (-c) d (-a) b (-y) = cut.1 c d a b y)
    (haux_E : ∀ cut ∈ auxCuts,
      E (fun z => cut.1 (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) ≤ cut.2)
    (haux_sum : (auxCuts.map Prod.snd).sum ≤ extraRhsB.ubOf)
    (hpt : ∀ c d a b y : ℝ,
      ((c = -1 ∧ d = 0) ∨ (c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 0)) →
      |a| + b ≤ 1 → 0 ≤ b → 0 ≤ y →
      0 ≤ evalEqListReal eqs (ratReal bp.r0) c d a b y +
          evalRowListReal bp lam (ratReal bp.r0) c d a b y +
          (auxCuts.map fun cut => cut.1 c d a b y).sum -
          sectionObjF9 a b (ratReal bp.r0))
    (hgap : evalDualExpectGap bp eqs lam extraRhsB = true) :
    E (fun z => sectionObjF9 (S.a r z) (S.b r z) r) < YuQ9.Spec.F9 r := by
  have hord := BoxParams.valid_order hbp.valid
  have hr0 : 0 ≤ r := le_trans hord.1.1 hbp.hr_lo
  have hrr0 : r ≤ ratReal bp.r0 := le_trans hbp.hr_hi hord.1.2.2.1
  have hr1 : r ≤ 1 := le_trans hrr0 hord.1.2.2.2
  have habs_r : |r| ≤ 1 := abs_le.mpr ⟨by linarith, hr1⟩
  have hpt_all := pointwise_nonneg_of_reflect S habs_r
    (fun c d a b y => evalEqListReal eqs (ratReal bp.r0) c d a b y +
      evalRowListReal bp lam (ratReal bp.r0) c d a b y +
      (auxCuts.map fun cut => cut.1 c d a b y).sum -
      sectionObjF9 a b (ratReal bp.r0))
    (fun c d a b y => by
      rw [evalEqListReal_reflect, evalRowListReal_reflect, auxCuts_sum_reflect auxCuts haux_refl, sectionObjF9_reflect])
    hpt
  have hdom : E (fun z => sectionObjF9 (S.a r z) (S.b r z) (ratReal bp.r0)) ≤
      E (fun z => evalEqListReal eqs (ratReal bp.r0) (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) +
                  evalRowListReal bp lam (ratReal bp.r0) (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) +
      E (fun z => (auxCuts.map fun cut => cut.1 (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)).sum) := by
    rw [← E_add]
    exact E_mono fun z => by linarith [hpt_all z]
  have hmono := E_F9_section_le_anchor S hr0 hrr0
  have haux_le := E_auxCuts_sum_le S r auxCuts haux_E
  have hgap_lt := (evalDualExpectGap_sound S hbp hgap).2
  linarith

/-- **Section-Level Dual Leaf Soundness (Simple Scalar Gap Variant)** using `evalDualExpectGapSimple`. -/
theorem sectionLeafDual_strict_neg_simple {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) {bp : BoxParams} {r : ℝ}
    {eqs lam : List (ℕ × RatPair)} {extraRhsB urCorrB : B}
    (auxCuts : List ((ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) × ℝ))
    (hbp : bp.Sound r S.β S.v)
    (haux_refl : ∀ cut ∈ auxCuts, ∀ c d a b y, cut.1 (-c) d (-a) b (-y) = cut.1 c d a b y)
    (haux_E : ∀ cut ∈ auxCuts,
      E (fun z => cut.1 (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) ≤ cut.2)
    (haux_sum : (auxCuts.map Prod.snd).sum ≤ extraRhsB.ubOf)
    (hUdiff :
      E (fun z => evalEqListReal eqs (ratReal bp.r0) (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) +
                  evalRowListReal bp lam (ratReal bp.r0) (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) -
      E (fun z => evalEqListReal eqs r (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) +
                  evalRowListReal bp lam r (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) ≤ urCorrB.ubOf)
    (hpt : ∀ c d a b y : ℝ,
      ((c = -1 ∧ d = 0) ∨ (c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 0)) →
      |a| + b ≤ 1 → 0 ≤ b → 0 ≤ y →
      0 ≤ evalEqListReal eqs (ratReal bp.r0) c d a b y +
          evalRowListReal bp lam (ratReal bp.r0) c d a b y +
          (auxCuts.map fun cut => cut.1 c d a b y).sum -
          sectionObjF9 a b (ratReal bp.r0))
    (hgap : evalDualExpectGapSimple bp eqs lam extraRhsB urCorrB = true) :
    E (fun z => sectionObjF9 (S.a r z) (S.b r z) r) < YuQ9.Spec.F9 r := by
  have hord := BoxParams.valid_order hbp.valid
  have hr0 : 0 ≤ r := le_trans hord.1.1 hbp.hr_lo
  have hrr0 : r ≤ ratReal bp.r0 := le_trans hbp.hr_hi hord.1.2.2.1
  have hr1 : r ≤ 1 := le_trans hrr0 hord.1.2.2.2
  have habs_r : |r| ≤ 1 := abs_le.mpr ⟨by linarith, hr1⟩
  have hpt_all := pointwise_nonneg_of_reflect S habs_r
    (fun c d a b y => evalEqListReal eqs (ratReal bp.r0) c d a b y +
      evalRowListReal bp lam (ratReal bp.r0) c d a b y +
      (auxCuts.map fun cut => cut.1 c d a b y).sum -
      sectionObjF9 a b (ratReal bp.r0))
    (fun c d a b y => by
      rw [evalEqListReal_reflect, evalRowListReal_reflect, auxCuts_sum_reflect auxCuts haux_refl, sectionObjF9_reflect])
    hpt
  have hdom : E (fun z => sectionObjF9 (S.a r z) (S.b r z) (ratReal bp.r0)) ≤
      E (fun z => evalEqListReal eqs (ratReal bp.r0) (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) +
                  evalRowListReal bp lam (ratReal bp.r0) (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) +
      E (fun z => (auxCuts.map fun cut => cut.1 (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)).sum) := by
    rw [← E_add]
    exact E_mono fun z => by linarith [hpt_all z]
  have hmono := E_F9_section_le_anchor S hr0 hrr0
  have haux_le := E_auxCuts_sum_le S r auxCuts haux_E
  have hgap_lt := (evalDualExpectGapSimple_sound S hbp hgap).2.2
  linarith

/-! ### Cube-to-Section Bridge on `Fin N → Bool` (`leafDual_strict_neg`) -/

/-- Coordinate-splitting equivalence `Option { j : Fin N // j ≠ i₀ } ≃ Fin N` mapping `none ↦ i₀`. -/
def splitCoordEquiv {N : ℕ} (i₀ : Fin N) : Option { j : Fin N // j ≠ i₀ } ≃ Fin N where
  toFun
    | none => i₀
    | some j => j.1
  invFun j := if h : j = i₀ then none else some ⟨j, h⟩
  left_inv
    | none => by simp
    | some ⟨j, hj⟩ => by simp [hj]
  right_inv j := by by_cases h : j = i₀ <;> simp [h]

/-- Pullback of a Boolean function `g : (Fin N → Bool) → ℝ` along `splitCoordEquiv i₀`. -/
def pullSplit {N : ℕ} (i₀ : Fin N) (g : (Fin N → Bool) → ℝ) :
    (Option { j : Fin N // j ≠ i₀ } → Bool) → ℝ :=
  fun y => g (y ∘ (splitCoordEquiv i₀).symm)

private lemma E_pullSplit {N : ℕ} (i₀ : Fin N) (f : (Fin N → Bool) → ℝ) :
    E (pullSplit i₀ f) = E f := by
  unfold E pullSplit
  let eC : (Option { j : Fin N // j ≠ i₀ } → Bool) ≃ (Fin N → Bool) :=
    Equiv.arrowCongr (splitCoordEquiv i₀) (Equiv.refl Bool)
  have hcard : Fintype.card (Option { j : Fin N // j ≠ i₀ }) = Fintype.card (Fin N) :=
    Fintype.card_congr (splitCoordEquiv i₀)
  rw [hcard]
  congr 1
  exact Fintype.sum_equiv eC (fun y => f (y ∘ (splitCoordEquiv i₀).symm)) f (fun _ => rfl)

private lemma T_pullSplit {N : ℕ} (i₀ : Fin N) (r : ℝ) (f : (Fin N → Bool) → ℝ)
    (y : Option { j : Fin N // j ≠ i₀ } → Bool) :
    T r (pullSplit i₀ f) y = T r f (y ∘ (splitCoordEquiv i₀).symm) := by
  unfold T pullSplit
  let eC : (Option { j : Fin N // j ≠ i₀ } → Bool) ≃ (Fin N → Bool) :=
    Equiv.arrowCongr (splitCoordEquiv i₀) (Equiv.refl Bool)
  refine Fintype.sum_equiv eC _ _ fun z => ?_
  congr 1
  refine Fintype.prod_equiv (splitCoordEquiv i₀) _ _ fun j => ?_
  simp only [eC, Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply, Equiv.symm_apply_apply]

private lemma fc_pullSplit_none {N : ℕ} (i₀ : Fin N) (g : (Fin N → Bool) → ℝ) :
    fc (pullSplit i₀ g) {none} = fc g {i₀} := by
  unfold fc
  rw [← E_pullSplit i₀]
  congr 1; funext y
  simp [pullSplit, chi_singleton, splitCoordEquiv]

private lemma fc_pullSplit_some {N : ℕ} (i₀ : Fin N) (g : (Fin N → Bool) → ℝ)
    (j : { j : Fin N // j ≠ i₀ }) :
    fc (pullSplit i₀ g) {some j} = fc g {j.1} := by
  unfold fc
  rw [← E_pullSplit i₀]
  congr 1; funext y
  simp [pullSplit, chi_singleton, splitCoordEquiv, j.2]

/-- Construct the `SectionLaw` of a balanced monotone Boolean function `g : (Fin N → Bool) → ℝ`
split along a maximal level-1 coordinate `i₀ : Fin N`. -/
noncomputable def sectionLawOfFin {N : ℕ} {g : (Fin N → Bool) → ℝ} {i₀ : Fin N}
    (hbal : YuQ9.Spec.IsBalanced g) (hbool : YuQ9.Spec.IsBoolean g)
    (hmono : YuQ9.Bridge.IsMonotone g)
    (hmax : ∀ i : Fin N, |fc g {i}| ≤ fc g {i₀}) :
    SectionLaw { j : Fin N // j ≠ i₀ } :=
  SectionLaw.ofBalancedBoolean
    (g := pullSplit i₀ g)
    (by rw [E_pullSplit]; exact (YuQ9.Bridge.isBalanced_iff_qstab g).mp hbal)
    (fun y => hbool _)
    (fun z => by
      apply hmono
      intro j
      simp only [Function.comp_apply, splitCoordEquiv, Equiv.coe_fn_symm_mk]
      split_ifs
      · simp [QStab.HC.ocons]
      · exact le_rfl)
    (fun j => by rw [fc_pullSplit_some, fc_pullSplit_none]; exact hmax j.1)

lemma sectionLawOfFin_β {N : ℕ} {g : (Fin N → Bool) → ℝ} {i₀ : Fin N}
    (hbal : YuQ9.Spec.IsBalanced g) (hbool : YuQ9.Spec.IsBoolean g)
    (hmono : YuQ9.Bridge.IsMonotone g)
    (hmax : ∀ i : Fin N, |fc g {i}| ≤ fc g {i₀}) :
    (sectionLawOfFin hbal hbool hmono hmax).β = fc g {i₀} := by
  rw [← fc_pullSplit_none i₀ g]
  unfold sectionLawOfFin SectionLaw.ofBalancedBoolean SectionLaw.β fc
  rw [QStab.HC.E_option, QStab.HC.E_half_add]
  congr 1; funext z; simp [chi_singleton, sgn]; ring

lemma sectionLawOfFin_W1 {N : ℕ} {g : (Fin N → Bool) → ℝ} {i₀ : Fin N}
    (hbal : YuQ9.Spec.IsBalanced g) (hbool : YuQ9.Spec.IsBoolean g)
    (hmono : YuQ9.Bridge.IsMonotone g)
    (hmax : ∀ i : Fin N, |fc g {i}| ≤ fc g {i₀}) :
    (sectionLawOfFin hbal hbool hmono hmax).β ^ 2 +
      (sectionLawOfFin hbal hbool hmono hmax).v = W1 g := by
  have hW := SectionLaw.W1_eq_β_sq_add_v
    (g := pullSplit i₀ g)
    (by rw [E_pullSplit]; exact (YuQ9.Bridge.isBalanced_iff_qstab g).mp hbal)
    (fun y => hbool _)
    (fun z => by
      apply hmono; intro j
      simp only [Function.comp_apply, splitCoordEquiv, Equiv.coe_fn_symm_mk]
      split_ifs
      · simp [QStab.HC.ocons]
      · exact le_rfl)
    (fun j => by rw [fc_pullSplit_some, fc_pullSplit_none]; exact hmax j.1)
  change W1 (pullSplit i₀ g) = _ at hW
  unfold sectionLawOfFin
  rw [← hW]
  unfold W1
  refine Fintype.sum_equiv (splitCoordEquiv i₀) _ _ fun j => ?_
  cases j with
  | none => rw [fc_pullSplit_none]; rfl
  | some j' => rw [fc_pullSplit_some]; rfl

lemma expect_F9_eq_sectionLawOfFin {N : ℕ} {g : (Fin N → Bool) → ℝ} {i₀ : Fin N}
    (hbal : YuQ9.Spec.IsBalanced g) (hbool : YuQ9.Spec.IsBoolean g)
    (hmono : YuQ9.Bridge.IsMonotone g)
    (hmax : ∀ i : Fin N, |fc g {i}| ≤ fc g {i₀}) (r : ℝ) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp r g x)) =
      E (fun z => sectionObjF9
        ((sectionLawOfFin hbal hbool hmono hmax).a r z)
        ((sectionLawOfFin hbal hbool hmono hmax).b r z) r) := by
  rw [YuQ9.Bridge.expect_eq_qstab]
  have h1 : E (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp r g x)) =
      E (fun y => YuQ9.Spec.F9 (T r (pullSplit i₀ g) y)) := by
    rw [← E_pullSplit i₀]
    congr 1; funext y
    rw [T_pullSplit]; rfl
  rw [h1]
  exact SectionLaw.E_F9_section_avg _ _ _ _ r

/-- **Master Cube-Level Dual Leaf Soundness Theorem (`leafDual_strict_neg`)**:
For any balanced monotone Boolean `g : (Fin N → Bool) → ℝ` with maximal level-1 coordinate `i₀`,
putting `S := sectionLawOfFin hbal hbool hmono hmax`, if `S` lies in box `bp`, pointwise
nonnegativity holds on `0 ≤ y` at anchor `bp.r0` with arbitrary proved reflection-invariant
auxiliary cuts `auxCuts` (Fourier / Lorenz / EP3 / Weven / LowBeta) summing to `≤ extraRhsB.ubOf`,
and `evalDualExpectGap bp eqs lam extraRhsB = true`, then
**`YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp r g x)) < YuQ9.Spec.F9 r`** strictly! -/
theorem leafDual_strict_neg {N : ℕ} {g : (Fin N → Bool) → ℝ} {i₀ : Fin N}
    {bp : BoxParams} {r : ℝ}
    {eqs lam : List (ℕ × RatPair)} {extraRhsB : B}
    (hbal : YuQ9.Spec.IsBalanced g) (hbool : YuQ9.Spec.IsBoolean g)
    (hmono : YuQ9.Bridge.IsMonotone g)
    (hmax : ∀ i : Fin N, |fc g {i}| ≤ fc g {i₀})
    (auxCuts : List ((ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) × ℝ))
    (hbp : bp.Sound r (fc g {i₀}) (W1 g - fc g {i₀} ^ 2))
    (haux_refl : ∀ cut ∈ auxCuts, ∀ c d a b y, cut.1 (-c) d (-a) b (-y) = cut.1 c d a b y)
    (haux_E : ∀ cut ∈ auxCuts,
      let S := sectionLawOfFin hbal hbool hmono hmax
      E (fun z => cut.1 (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) ≤ cut.2)
    (haux_sum : (auxCuts.map Prod.snd).sum ≤ extraRhsB.ubOf)
    (hpt : ∀ c d a b y : ℝ,
      ((c = -1 ∧ d = 0) ∨ (c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 0)) →
      |a| + b ≤ 1 → 0 ≤ b → 0 ≤ y →
      0 ≤ evalEqListReal eqs (ratReal bp.r0) c d a b y +
          evalRowListReal bp lam (ratReal bp.r0) c d a b y +
          (auxCuts.map fun cut => cut.1 c d a b y).sum -
          sectionObjF9 a b (ratReal bp.r0))
    (hgap : evalDualExpectGap bp eqs lam extraRhsB = true) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp r g x)) < YuQ9.Spec.F9 r := by
  rw [expect_F9_eq_sectionLawOfFin hbal hbool hmono hmax r]
  have hβ := sectionLawOfFin_β hbal hbool hmono hmax
  have hW := sectionLawOfFin_W1 hbal hbool hmono hmax
  have hv : (sectionLawOfFin hbal hbool hmono hmax).v = W1 g - fc g {i₀} ^ 2 := by rw [hβ] at hW; linarith
  have hbpS : bp.Sound r (sectionLawOfFin hbal hbool hmono hmax).β
      (sectionLawOfFin hbal hbool hmono hmax).v := by rw [hβ, hv]; exact hbp
  exact sectionLeafDual_strict_neg (sectionLawOfFin hbal hbool hmono hmax) auxCuts hbpS
    haux_refl haux_E haux_sum hpt hgap

/-- **Cube-Level Dual Leaf Soundness (Simple Scalar Gap Variant)** using `evalDualExpectGapSimple`. -/
theorem leafDual_strict_neg_simple {N : ℕ} {g : (Fin N → Bool) → ℝ} {i₀ : Fin N}
    {bp : BoxParams} {r : ℝ}
    {eqs lam : List (ℕ × RatPair)} {extraRhsB urCorrB : B}
    (hbal : YuQ9.Spec.IsBalanced g) (hbool : YuQ9.Spec.IsBoolean g)
    (hmono : YuQ9.Bridge.IsMonotone g)
    (hmax : ∀ i : Fin N, |fc g {i}| ≤ fc g {i₀})
    (auxCuts : List ((ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) × ℝ))
    (hbp : bp.Sound r (fc g {i₀}) (W1 g - fc g {i₀} ^ 2))
    (haux_refl : ∀ cut ∈ auxCuts, ∀ c d a b y, cut.1 (-c) d (-a) b (-y) = cut.1 c d a b y)
    (haux_E : ∀ cut ∈ auxCuts,
      let S := sectionLawOfFin hbal hbool hmono hmax
      E (fun z => cut.1 (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) ≤ cut.2)
    (haux_sum : (auxCuts.map Prod.snd).sum ≤ extraRhsB.ubOf)
    (hUdiff :
      let S := sectionLawOfFin hbal hbool hmono hmax
      E (fun z => evalEqListReal eqs (ratReal bp.r0) (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) +
                  evalRowListReal bp lam (ratReal bp.r0) (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) -
      E (fun z => evalEqListReal eqs r (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) +
                  evalRowListReal bp lam r (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) ≤ urCorrB.ubOf)
    (hpt : ∀ c d a b y : ℝ,
      ((c = -1 ∧ d = 0) ∨ (c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 0)) →
      |a| + b ≤ 1 → 0 ≤ b → 0 ≤ y →
      0 ≤ evalEqListReal eqs (ratReal bp.r0) c d a b y +
          evalRowListReal bp lam (ratReal bp.r0) c d a b y +
          (auxCuts.map fun cut => cut.1 c d a b y).sum -
          sectionObjF9 a b (ratReal bp.r0))
    (hgap : evalDualExpectGapSimple bp eqs lam extraRhsB urCorrB = true) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp r g x)) < YuQ9.Spec.F9 r := by
  rw [expect_F9_eq_sectionLawOfFin hbal hbool hmono hmax r]
  have hβ := sectionLawOfFin_β hbal hbool hmono hmax
  have hW := sectionLawOfFin_W1 hbal hbool hmono hmax
  have hv : (sectionLawOfFin hbal hbool hmono hmax).v = W1 g - fc g {i₀} ^ 2 := by rw [hβ] at hW; linarith
  have hbpS : bp.Sound r (sectionLawOfFin hbal hbool hmono hmax).β
      (sectionLawOfFin hbal hbool hmono hmax).v := by rw [hβ, hv]; exact hbp
  exact sectionLeafDual_strict_neg_simple (sectionLawOfFin hbal hbool hmono hmax) auxCuts hbpS
    haux_refl haux_E haux_sum hUdiff hpt hgap

/-! ## 5. Fast `< 1s` `decide +kernel` Smoke Checks -/

private def smokeBoxParseval : BoxParams :=
  BoxParams.mkExact (1, 2) (1, 2) (1, 2) (3, 5) (7, 10) (1, 2) (3, 5)

private def smokeBoxW1Hi : BoxParams :=
  BoxParams.mkExact (1, 2) (1, 2) (1, 2) (7, 10) (4, 5) (1, 2) (3, 5) true true

private def smokeBoxW1Gt25 : BoxParams :=
  BoxParams.mkExact (1, 2) (1, 2) (1, 2) (1, 2) (3, 5) (1, 5) (3, 10) false false

private def smokeBoxDual : BoxParams :=
  BoxParams.mkExact (1, 2) (11, 20) (11, 20) (1, 10) (1, 5) (1, 10) (1, 5) true true

theorem smoke_exclSourceParseval : exclSourceParsevalOK smokeBoxParseval = true := by
  decide +kernel

theorem smoke_exclW1Range : exclW1RangeOK smokeBoxW1Hi = true := by
  decide +kernel

theorem smoke_exclW1Gt25 : exclW1Gt25OK smokeBoxW1Gt25 = true := by
  decide +kernel

theorem smoke_banned_rejected :
    isRowAllowed smokeBoxDual 38 = false ∧
    isRowAllowed smokeBoxDual 39 = false ∧
    isRowAllowed smokeBoxDual 67 = false ∧
    isRowAllowed smokeBoxDual 75 = false ∧
    isRowAllowed smokeBoxDual 97 = false ∧
    isRowAllowed smokeBoxDual 98 = false ∧
    isRowAllowed smokeBoxW1Gt25 5 = false ∧
    isRowAllowed smokeBoxW1Gt25 6 = false ∧
    isRowAllowed smokeBoxW1Gt25 76 = false := by
  decide +kernel

/-- Sample certified degree-10 Bernstein Base97 dual expectation gap check (`F_9(1/2) ≈ 18.21`). -/
theorem smoke_dualExpectGap :
    evalDualExpectGap smokeBoxDual
      [(0, (1, 1)), (3, (1, 10))]
      [(0, (2, 1)), (2, (3, 1)), (11, (1, 2)), (12, (1, 2))] = true := by
  decide +kernel

theorem smoke_dualExpectGapSimple :
    evalDualExpectGapSimple smokeBoxDual
      [(0, (1, 1))]
      [(0, (2, 1)), (2, (3, 1)), (11, (1, 2))] = true := by
  decide +kernel

end YuQ9.Cert.Base97Sound


