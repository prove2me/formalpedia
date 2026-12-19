-- Prove2me | Definitions.hex_a1.hex_bb.Def_YuQ9_Cert_LeafPolyBridgeRows
-- name    : YuQ9_Cert_LeafPolyBridgeRows
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T12:49:02.427387+00:00
-- url     : https://prove2.me/theorems/a1bbb363-fb57-5171-84e1-1248530b145c
-- title:
--   YuQ9.Cert.LeafPolyBridgeRows: verbatim lift of upstream YuQ9/Cert/LeafPolyBridgeRows.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Cert/LeafPolyBridgeRows.lean into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and Mathlib module imports are kept as they are; the body is otherwise byte-identical to upstream: 33 public constants. The header carries only the provider cards the body actually needs, and the whole transitive import closure was checked for duplicate public constants, populated namespaces and name coverage before submission. Part of the YuQ9/Headline downstream lane.

import Definitions.hex_c8.hex_37.Def_YuQ9_Cert_Base97Sound
import Definitions.hex_01.hex_a8.Def_YuQ9_Cert_LeafPolyBridgeEval
import Definitions.hex_6c.hex_99.Def_YuQ9_Cert_Part3D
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
# `YuQ9.Cert.LeafPolyBridgeRows`: Algebraic Soundness of Exact Row Polynomials (`h₀..h₄`, Rows `0..114`)

Proves `DualPolyAcc.Sound` for:
1. `DualPolyAcc.addScaled_sound` (list concatenation & scaling preserves exact real evaluation + `Bmem c00B`).
2. `negSectionObjF9Poly_sound` (exact degree-8 binomial expansion of `-sectionObjF9(a, b, r₀)`).
3. `eqExactPoly_sound` (all 5 equalities `h₀..h₄`).
4. `rowExactPoly_sound` (all 102 active Base97 / HC / RHC rows `0..37, 40..66, 76..96, 99..114`,
   matching `Base97Sound.rowPolyReal` verbatim).

Used by `YuQ9/Cert/LeafPolyBridge.lean` to prove master leaf soundness.
-/

set_option autoImplicit false

namespace YuQ9.Cert.LeafPolyBridge

open YuHalf.Cert QStab YuQ9.Cert YuQ9.Cert.Base97Eval YuQ9.Cert.Base97Sound
open YuQ9.Base97 YuQ9.Base97.Rows YuQ9.Base97.Stein YuQ9.Base97.BernsteinUr

/-! ## 1. Basic `QInt` / `RatPair` Bridges & Real Denotation of `DualPolyAcc` -/

lemma hbsel_true {α : Type} (t e : α) : LeafPolyBridge.bsel true t e = t := rfl
lemma hbsel_false {α : Type} (t e : α) : LeafPolyBridge.bsel false t e = e := rfl

lemma rpToQ_valid_iff (q : RatPair) : (rpToQ q).valid = true ↔ Base97Eval.qValid q = true :=
  Iff.rfl

lemma rpToQ_toReal (q : RatPair) : (rpToQ q).toReal = ratReal q := rfl

lemma qToRP_ratReal (q : QInt) : ratReal (qToRP q) = q.toReal := rfl

lemma qPow_valid {q : QInt} (hq : q.valid = true) : ∀ n : ℕ, (qPow q n).valid = true
  | 0 => QInt.one_valid
  | 1 => qNorm_valid hq
  | n + 2 => qMulN_valid hq (qPow_valid hq (n + 1))

lemma qPow_toReal {q : QInt} (hq : q.valid = true) : ∀ n : ℕ, (qPow q n).toReal = q.toReal ^ n
  | 0 => by simp [qPow]
  | 1 => by simp [qPow, qNorm_toReal hq]
  | n + 2 => by
    change (qMulN q (qPow q (n + 1))).toReal = q.toReal ^ (n + 2)
    rw [qMulN_toReal hq (qPow_valid hq (n + 1)), qPow_toReal hq (n + 1)]
    ring

lemma srcCQ_valid (st : SrcState) : (srcCQ st).valid = true := by
  cases st <;> rfl

lemma srcDQ_valid (st : SrcState) : (srcDQ st).valid = true := by
  cases st <;> rfl

lemma srcCQ_toReal (st : SrcState) : (srcCQ st).toReal = st.cReal := by
  cases st <;> simp [srcCQ, SrcState.cReal]

lemma srcDQ_toReal (st : SrcState) : (srcDQ st).toReal = st.dReal := by
  cases st <;> simp [srcDQ, SrcState.dReal]

lemma Bmem_qIntToB (q : QInt) : Bmem (qIntToB q) q.toReal := by
  unfold qIntToB
  cases h : q.valid
  · rw [hbsel_false]; intro hok; cases hok
  · rw [hbsel_true]; exact Bmem_ofRat q.n q.d

lemma qSecSlope_valid_toReal {vLo vHi : QInt} (hlo : vLo.valid = true) (hhi : vHi.valid = true)
    (hle : vLo.toReal ≤ vHi.toReal) (j : ℕ) :
    (qSecSlope vLo vHi j).valid = true ∧
      (qSecSlope vLo vHi j).toReal = secSlope vLo.toReal vHi.toReal j := by
  unfold qSecSlope secSlope
  cases heq : YuQ9.Cert.qEq vLo vHi
  · rw [hbsel_false]
    have hne : vLo.toReal ≠ vHi.toReal := by
      intro h
      have h1 : YuQ9.Cert.qEq vLo vHi = true := by
        rw [YuQ9.Cert.qEq, YuQ9.Cert.band_eq_true, YuQ9.Cert.band_eq_true, YuQ9.Cert.intBeq_iff]
        refine ⟨hlo, hhi, ?_⟩
        have hd1 : (vLo.d : ℝ) ≠ 0 := (QInt.d_pos hlo).ne'
        have hd2 : (vHi.d : ℝ) ≠ 0 := (QInt.d_pos hhi).ne'
        unfold QInt.toReal at h
        have hR : (vLo.n : ℝ) * (vHi.d : ℝ) = (vHi.n : ℝ) * (vLo.d : ℝ) :=
          (div_eq_div_iff hd1 hd2).mp h
        exact_mod_cast hR
      rw [h1] at heq; cases heq
    have hsub_v := qSubN_valid hhi hlo
    have hsub_r : (qSubN vHi vLo).toReal = vHi.toReal - vLo.toReal := qSubN_toReal hhi hlo
    have hsub_ne : (qSubN vHi vLo).n ≠ 0 := by
      intro h0
      have hr0 : (qSubN vHi vLo).toReal = 0 := by simp [QInt.toReal, h0]
      exact hne (by linarith)
    have hnum_v := qSubN_valid (qPow_valid hhi j) (qPow_valid hlo j)
    refine ⟨qDivN_valid hnum_v hsub_ne, ?_⟩
    rw [if_neg hne, qDivN_toReal hnum_v hsub_v hsub_ne,
        qSubN_toReal (qPow_valid hhi j) (qPow_valid hlo j),
        qPow_toReal hhi j, qPow_toReal hlo j, hsub_r]
  · rw [hbsel_true]
    have hveq : vLo.toReal = vHi.toReal := (YuQ9.Cert.qEq_sound heq).2.2
    refine ⟨qMulN_valid (QInt.ofNat_valid j) (qPow_valid hlo (j - 1)), ?_⟩
    rw [if_pos hveq, show j.sub 1 = j - 1 from rfl,
        qMulN_toReal (QInt.ofNat_valid j) (qPow_valid hlo (j - 1)),
        QInt.ofNat_toReal, qPow_toReal hlo (j - 1)]

lemma qSecInt_valid_toReal {vLo vHi : QInt} (hlo : vLo.valid = true) (hhi : vHi.valid = true)
    (hle : vLo.toReal ≤ vHi.toReal) (j : ℕ) :
    (qSecInt vLo vHi j).valid = true ∧
      (qSecInt vLo vHi j).toReal = secInt vLo.toReal vHi.toReal j := by
  unfold qSecInt secInt
  cases heq : YuQ9.Cert.qEq vLo vHi
  · rw [hbsel_false]
    have hne : vLo.toReal ≠ vHi.toReal := by
      intro h
      have h1 : YuQ9.Cert.qEq vLo vHi = true := by
        rw [YuQ9.Cert.qEq, YuQ9.Cert.band_eq_true, YuQ9.Cert.band_eq_true, YuQ9.Cert.intBeq_iff]
        refine ⟨hlo, hhi, ?_⟩
        have hd1 : (vLo.d : ℝ) ≠ 0 := (QInt.d_pos hlo).ne'
        have hd2 : (vHi.d : ℝ) ≠ 0 := (QInt.d_pos hhi).ne'
        unfold QInt.toReal at h
        have hR : (vLo.n : ℝ) * (vHi.d : ℝ) = (vHi.n : ℝ) * (vLo.d : ℝ) :=
          (div_eq_div_iff hd1 hd2).mp h
        exact_mod_cast hR
      rw [h1] at heq; cases heq
    obtain ⟨hs_v, hs_r⟩ := qSecSlope_valid_toReal hlo hhi hle j
    refine ⟨qSubN_valid (qPow_valid hlo j) (qMulN_valid hs_v hlo), ?_⟩
    rw [if_neg hne, qSubN_toReal (qPow_valid hlo j) (qMulN_valid hs_v hlo),
        qPow_toReal hlo j, qMulN_toReal hs_v hlo, hs_r]
    unfold secSlope; rw [if_neg hne]
  · rw [hbsel_true]
    have hveq : vLo.toReal = vHi.toReal := (YuQ9.Cert.qEq_sound heq).2.2
    refine ⟨qMulN_valid (QInt.ofInt_valid _) (qPow_valid hlo j), ?_⟩
    rw [if_pos hveq, qMulN_toReal (QInt.ofInt_valid _) (qPow_valid hlo j), QInt.ofInt_toReal,
        qPow_toReal hlo j]
    have hcast : ((Int.sub 1 (Int.ofNat j) : ℤ) : ℝ) = 1 - (j : ℝ) := by
      change ((1 - (j : ℤ) : ℤ) : ℝ) = _; push_cast; ring
    rw [hcast]

/-- Real evaluation of exact bivariate rational monomial list. -/
noncomputable def evalBiQ (L : List (ℕ × ℕ × QInt)) (a b : ℝ) : ℝ :=
  (L.map fun (ia, ib, q) => q.toReal * a ^ ia * b ^ ib).sum

/-- Real evaluation of exact univariate rational monomial list. -/
noncomputable def evalUniQ (L : List (ℕ × QInt)) (y : ℝ) : ℝ :=
  (L.map fun (iy, q) => q.toReal * y ^ iy).sum

/-- Real evaluation of exact `√·`-RHC radical channels of `acc`. -/
noncomputable def evalRhcAcc (acc : DualPolyAcc) (a b : ℝ) : ℝ :=
  acc.wU.toReal * ((Real.sqrt ((1 + a - b) / 2) + Real.sqrt ((1 - a - b) / 2)) / 2) +
  acc.wB.toReal * Real.sqrt b +
  acc.wOB.toReal * Real.sqrt (1 - b) +
  acc.wV.toReal * ((Real.sqrt ((1 + a + b) / 2) + Real.sqrt ((1 - a + b) / 2)) / 2)

/-- Non-constant exact polynomial minus exact `√·`-RHC radicals of `acc`. -/
noncomputable def evalNonConst (acc : DualPolyAcc) (a b y : ℝ) : ℝ :=
  evalBiQ acc.fTerms a b + a * evalUniQ acc.aTerms y +
  b * evalUniQ acc.bTerms y + evalUniQ acc.cTerms y - evalRhcAcc acc a b

/-- Soundness predicate tying `acc : DualPolyAcc` to a real function `P : ℝ → ℝ → ℝ → ℝ`. -/
def DualPolyAcc.Sound (acc : DualPolyAcc) (P : ℝ → ℝ → ℝ → ℝ) : Prop :=
  acc.wU.valid = true ∧ acc.wB.valid = true ∧ acc.wOB.valid = true ∧ acc.wV.valid = true ∧
  ∃ c0 : ℝ, Bmem acc.c00B c0 ∧ ∀ a b y : ℝ, P a b y = evalNonConst acc a b y + c0

lemma evalBiQ_append (L1 L2 : List (ℕ × ℕ × QInt)) (a b : ℝ) :
    evalBiQ (List.append L1 L2) a b = evalBiQ L1 a b + evalBiQ L2 a b := by
  unfold evalBiQ; rw [show List.append L1 L2 = L1 ++ L2 from rfl, List.map_append, List.sum_append]

lemma evalUniQ_append (L1 L2 : List (ℕ × QInt)) (y : ℝ) :
    evalUniQ (List.append L1 L2) y = evalUniQ L1 y + evalUniQ L2 y := by
  unfold evalUniQ; rw [show List.append L1 L2 = L1 ++ L2 from rfl, List.map_append, List.sum_append]

lemma evalBiQ_scaleBiQ {w : QInt} (hw : w.valid = true) :
    ∀ (L : List (ℕ × ℕ × QInt)) (a b : ℝ),
      evalBiQ (DualPolyAcc.scaleBiQ w L) a b = w.toReal * evalBiQ L a b
  | [], _, _ => by simp [DualPolyAcc.scaleBiQ, evalBiQ]
  | (ia, ib, q) :: rest, a, b => by
    have ih := evalBiQ_scaleBiQ hw rest a b
    change ((qMulN w q).toReal * a ^ ia * b ^ ib) + evalBiQ (DualPolyAcc.scaleBiQ w rest) a b =
      w.toReal * (q.toReal * a ^ ia * b ^ ib + evalBiQ rest a b)
    have hq : (qMulN w q).toReal = w.toReal * q.toReal := by
      cases hqv : q.valid
      · have h0 : q.d = 0 := by
          have := (QInt.valid_iff q).not.mp (by rw [hqv]; decide); omega
        have hd0 : (qMulN w q).d = 0 := by
          unfold qMulN qNorm qMul
          simp only [h0, Nat.mul_eq, Nat.mul_zero, Nat.gcd_zero_right]
          cases (w.n * q.n).natAbs.beq 0
          · simp [YuQ9.Cert.bsel]; exact Nat.zero_div _
          · simp [YuQ9.Cert.bsel]
        simp [QInt.toReal, h0, hd0]
      · exact qMulN_toReal hw hqv
    rw [hq, ih]; ring

lemma evalUniQ_scaleUniQ {w : QInt} (hw : w.valid = true) :
    ∀ (L : List (ℕ × QInt)) (y : ℝ),
      evalUniQ (DualPolyAcc.scaleUniQ w L) y = w.toReal * evalUniQ L y
  | [], _ => by simp [DualPolyAcc.scaleUniQ, evalUniQ]
  | (iy, q) :: rest, y => by
    have ih := evalUniQ_scaleUniQ hw rest y
    change ((qMulN w q).toReal * y ^ iy) + evalUniQ (DualPolyAcc.scaleUniQ w rest) y =
      w.toReal * (q.toReal * y ^ iy + evalUniQ rest y)
    have hq : (qMulN w q).toReal = w.toReal * q.toReal := by
      cases hqv : q.valid
      · have h0 : q.d = 0 := by
          have := (QInt.valid_iff q).not.mp (by rw [hqv]; decide); omega
        have hd0 : (qMulN w q).d = 0 := by
          unfold qMulN qNorm qMul
          simp only [h0, Nat.mul_eq, Nat.mul_zero, Nat.gcd_zero_right]
          cases (w.n * q.n).natAbs.beq 0
          · simp [YuQ9.Cert.bsel]; exact Nat.zero_div _
          · simp [YuQ9.Cert.bsel]
        simp [QInt.toReal, h0, hd0]
      · exact qMulN_toReal hw hqv
    rw [hq, ih]; ring

lemma addQSkipZero_valid {a b : QInt} (ha : a.valid = true) (hb : b.valid = true) :
    (DualPolyAcc.addQSkipZero a b).valid = true := by
  unfold DualPolyAcc.addQSkipZero
  cases hb0 : intBeq b.n 0
  · rw [hbsel_false]
    cases ha0 : intBeq a.n 0
    · rw [hbsel_false]; exact qAddN_valid ha hb
    · rw [hbsel_true]; exact hb
  · rw [hbsel_true]; exact ha

lemma addQSkipZero_toReal {a b : QInt} (ha : a.valid = true) (hb : b.valid = true) :
    (DualPolyAcc.addQSkipZero a b).toReal = a.toReal + b.toReal := by
  unfold DualPolyAcc.addQSkipZero
  cases hb0 : intBeq b.n 0
  · rw [hbsel_false]
    cases ha0 : intBeq a.n 0
    · rw [hbsel_false]; exact qAddN_toReal ha hb
    · rw [hbsel_true]
      have ha_eq : a.n = 0 := (YuQ9.Cert.intBeq_iff _ _).mp ha0
      simp [QInt.toReal, ha_eq]
  · rw [hbsel_true]
    have hb_eq : b.n = 0 := (YuQ9.Cert.intBeq_iff _ _).mp hb0
    simp [QInt.toReal, hb_eq]

private lemma mulSkipZero_valid_toReal {w q : QInt} (hw : w.valid = true) (hq : q.valid = true) :
    (LeafPolyBridge.bsel (intBeq q.n 0) QInt.zero (qMulN w q)).valid = true ∧
    (LeafPolyBridge.bsel (intBeq q.n 0) QInt.zero (qMulN w q)).toReal = w.toReal * q.toReal := by
  cases hq0 : intBeq q.n 0
  · rw [hbsel_false]; exact ⟨qMulN_valid hw hq, qMulN_toReal hw hq⟩
  · rw [hbsel_true]
    have h0 : q.n = 0 := (YuQ9.Cert.intBeq_iff _ _).mp hq0
    exact ⟨QInt.zero_valid, by simp [QInt.toReal, QInt.zero, h0]⟩

theorem DualPolyAcc.addScaled_sound {w : QInt} {wB : B} {acc row : DualPolyAcc}
    {P Q : ℝ → ℝ → ℝ → ℝ}
    (hw : w.valid = true) (hwB : Bmem wB w.toReal)
    (hacc : acc.Sound P) (hrow : row.Sound Q) :
    (DualPolyAcc.addScaled w wB acc row).Sound (fun a b y => P a b y + w.toReal * Q a b y) := by
  obtain ⟨hu1, hb1, hob1, hv1, c1, hc1, hP⟩ := hacc
  obtain ⟨hu2, hb2, hob2, hv2, c2, hc2, hQ⟩ := hrow
  obtain ⟨mU_v, mU_r⟩ := mulSkipZero_valid_toReal hw hu2
  obtain ⟨mB_v, mB_r⟩ := mulSkipZero_valid_toReal hw hb2
  obtain ⟨mOB_v, mOB_r⟩ := mulSkipZero_valid_toReal hw hob2
  obtain ⟨mV_v, mV_r⟩ := mulSkipZero_valid_toReal hw hv2
  refine ⟨addQSkipZero_valid hu1 mU_v, addQSkipZero_valid hb1 mB_v,
          addQSkipZero_valid hob1 mOB_v, addQSkipZero_valid hv1 mV_v,
          c1 + w.toReal * c2, Bmem_add hc1 (Bmem_mul hwB hc2), fun a b y => ?_⟩
  dsimp only
  rw [hP a b y, hQ a b y]
  unfold evalNonConst DualPolyAcc.addScaled evalRhcAcc
  dsimp only
  rw [evalBiQ_append, evalUniQ_append, evalUniQ_append, evalUniQ_append,
      evalBiQ_scaleBiQ hw, evalUniQ_scaleUniQ hw, evalUniQ_scaleUniQ hw, evalUniQ_scaleUniQ hw,
      addQSkipZero_toReal hu1 mU_v, addQSkipZero_toReal hb1 mB_v,
      addQSkipZero_toReal hob1 mOB_v, addQSkipZero_toReal hv1 mV_v,
      mU_r, mB_r, mOB_r, mV_r]
  ring

/-! ## 2. Soundness of `negSectionObjF9Poly` & HC Binomial Lists -/

theorem negSectionObjF9Poly_sound {r0 : QInt} (hr0 : r0.valid = true) :
    (negSectionObjF9Poly r0).Sound (fun a b _ => -sectionObjF9 a b r0.toReal) := by
  refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, 0, Bmem_zero, fun a b y => ?_⟩
  unfold negSectionObjF9Poly evalNonConst evalBiQ evalUniQ evalRhcAcc sectionObjF9 YuQ9.Spec.F9
  have hr2v := qPow_valid hr0 2
  have hr4v := qPow_valid hr2v 2
  have hr6v := qMulN_valid hr4v hr2v
  have hr8v := qPow_valid hr4v 2
  have hr2 : (qPow r0 2).toReal = r0.toReal ^ 2 := qPow_toReal hr0 2
  have hr4 : (qPow (qPow r0 2) 2).toReal = r0.toReal ^ 4 := by
    rw [qPow_toReal hr2v 2, hr2]; ring
  have hr6 : (qMulN (qPow (qPow r0 2) 2) (qPow r0 2)).toReal = r0.toReal ^ 6 := by
    rw [qMulN_toReal hr4v hr2v, hr4, hr2]; ring
  have hr8 : (qPow (qPow (qPow r0 2) 2) 2).toReal = r0.toReal ^ 8 := by
    rw [qPow_toReal hr4v 2, hr4]; ring
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    QInt.zero_toReal, QInt.ofInt_toReal,
    qMulN_toReal (QInt.ofInt_valid _) hr2v, qMulN_toReal (QInt.ofInt_valid _) hr4v,
    qMulN_toReal (QInt.ofInt_valid _) hr6v, qMulN_toReal (QInt.ofInt_valid _) hr8v,
    hr2, hr4, hr6, hr8]
  push_cast
  ring

private lemma evalBiQ_binomOnePlusQ_sub (k : ℕ) (hk : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 6) (a b : ℝ) :
    evalBiQ (binomOnePlusQ k true) a b + 1 = (1 - b) ^ k := by
  rcases hk with rfl | rfl | rfl | rfl
  · change evalBiQ [(0, 2, ⟨1, 1⟩), (0, 1, ⟨-2, 1⟩)] a b + 1 = _; simp [evalBiQ, QInt.toReal]; ring
  · change evalBiQ [(0, 3, ⟨-1, 1⟩), (0, 2, ⟨3, 1⟩), (0, 1, ⟨-3, 1⟩)] a b + 1 = _; simp [evalBiQ, QInt.toReal]; ring
  · change evalBiQ [(0, 4, ⟨1, 1⟩), (0, 3, ⟨-4, 1⟩), (0, 2, ⟨6, 1⟩), (0, 1, ⟨-4, 1⟩)] a b + 1 = _
    simp [evalBiQ, QInt.toReal]; ring
  · change evalBiQ [(0, 6, ⟨1, 1⟩), (0, 5, ⟨-6, 1⟩), (0, 4, ⟨15, 1⟩), (0, 3, ⟨-20, 1⟩),
        (0, 2, ⟨15, 1⟩), (0, 1, ⟨-6, 1⟩)] a b + 1 = _
    simp [evalBiQ, QInt.toReal]; ring

private lemma evalBiQ_hcUVPolyQ_u (k : ℕ) (hk : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 6 ∨ k = 8) (a b : ℝ) :
    evalBiQ (hcUVPolyQ k true) a b + (1 : ℝ) / (2 ^ k : ℕ) =
      (((1 - b + a) / 2) ^ k + ((1 - b - a) / 2) ^ k) / 2 := by
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · have h : hcUVPolyQ 2 true = [(2, 0, ⟨1, 4⟩), (0, 2, ⟨1, 4⟩), (0, 1, ⟨-1, 2⟩)] := by decide
    rw [h]; simp [evalBiQ, QInt.toReal]; ring
  · have h : hcUVPolyQ 3 true = [(2, 1, ⟨-3, 8⟩), (2, 0, ⟨3, 8⟩), (0, 3, ⟨-1, 8⟩), (0, 2, ⟨3, 8⟩), (0, 1, ⟨-3, 8⟩)] := by decide
    rw [h]; simp [evalBiQ, QInt.toReal]; ring
  · have h : hcUVPolyQ 4 true = [(4, 0, ⟨1, 16⟩), (2, 2, ⟨3, 8⟩), (2, 1, ⟨-3, 4⟩), (2, 0, ⟨3, 8⟩),
        (0, 4, ⟨1, 16⟩), (0, 3, ⟨-1, 4⟩), (0, 2, ⟨3, 8⟩), (0, 1, ⟨-1, 4⟩)] := by decide
    rw [h]; simp [evalBiQ, QInt.toReal]; ring
  · have h : hcUVPolyQ 6 true = [(6, 0, ⟨1, 64⟩), (4, 2, ⟨15, 64⟩), (4, 1, ⟨-15, 32⟩), (4, 0, ⟨15, 64⟩),
        (2, 4, ⟨15, 64⟩), (2, 3, ⟨-15, 16⟩), (2, 2, ⟨45, 32⟩), (2, 1, ⟨-15, 16⟩), (2, 0, ⟨15, 64⟩),
        (0, 6, ⟨1, 64⟩), (0, 5, ⟨-3, 32⟩), (0, 4, ⟨15, 64⟩), (0, 3, ⟨-5, 16⟩), (0, 2, ⟨15, 64⟩), (0, 1, ⟨-3, 32⟩)] := by decide
    rw [h]; simp [evalBiQ, QInt.toReal]; ring
  · have h : hcUVPolyQ 8 true = [(8, 0, ⟨1, 256⟩), (6, 2, ⟨7, 64⟩), (6, 1, ⟨-7, 32⟩), (6, 0, ⟨7, 64⟩),
        (4, 4, ⟨35, 128⟩), (4, 3, ⟨-35, 32⟩), (4, 2, ⟨105, 64⟩), (4, 1, ⟨-35, 32⟩), (4, 0, ⟨35, 128⟩),
        (2, 6, ⟨7, 64⟩), (2, 5, ⟨-21, 32⟩), (2, 4, ⟨105, 64⟩), (2, 3, ⟨-35, 16⟩), (2, 2, ⟨105, 64⟩),
        (2, 1, ⟨-21, 32⟩), (2, 0, ⟨7, 64⟩), (0, 8, ⟨1, 256⟩), (0, 7, ⟨-1, 32⟩), (0, 6, ⟨7, 64⟩),
        (0, 5, ⟨-7, 32⟩), (0, 4, ⟨35, 128⟩), (0, 3, ⟨-7, 32⟩), (0, 2, ⟨7, 64⟩), (0, 1, ⟨-1, 32⟩)] := by decide
    rw [h]; simp [evalBiQ, QInt.toReal]; ring

private lemma evalBiQ_hcUVPolyQ_v (k : ℕ) (hk : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 6) (a b : ℝ) :
    evalBiQ (hcUVPolyQ k false) a b + (1 : ℝ) / (2 ^ k : ℕ) =
      (((1 + b + a) / 2) ^ k + ((1 + b - a) / 2) ^ k) / 2 := by
  rcases hk with rfl | rfl | rfl | rfl
  · have h : hcUVPolyQ 2 false = [(2, 0, ⟨1, 4⟩), (0, 2, ⟨1, 4⟩), (0, 1, ⟨1, 2⟩)] := by decide
    rw [h]; simp [evalBiQ, QInt.toReal]; ring
  · have h : hcUVPolyQ 3 false = [(2, 1, ⟨3, 8⟩), (2, 0, ⟨3, 8⟩), (0, 3, ⟨1, 8⟩), (0, 2, ⟨3, 8⟩), (0, 1, ⟨3, 8⟩)] := by decide
    rw [h]; simp [evalBiQ, QInt.toReal]; ring
  · have h : hcUVPolyQ 4 false = [(4, 0, ⟨1, 16⟩), (2, 2, ⟨3, 8⟩), (2, 1, ⟨3, 4⟩), (2, 0, ⟨3, 8⟩),
        (0, 4, ⟨1, 16⟩), (0, 3, ⟨1, 4⟩), (0, 2, ⟨3, 8⟩), (0, 1, ⟨1, 4⟩)] := by decide
    rw [h]; simp [evalBiQ, QInt.toReal]; ring
  · have h : hcUVPolyQ 6 false = [(6, 0, ⟨1, 64⟩), (4, 2, ⟨15, 64⟩), (4, 1, ⟨15, 32⟩), (4, 0, ⟨15, 64⟩),
        (2, 4, ⟨15, 64⟩), (2, 3, ⟨15, 16⟩), (2, 2, ⟨45, 32⟩), (2, 1, ⟨15, 16⟩), (2, 0, ⟨15, 64⟩),
        (0, 6, ⟨1, 64⟩), (0, 5, ⟨3, 32⟩), (0, 4, ⟨15, 64⟩), (0, 3, ⟨5, 16⟩), (0, 2, ⟨15, 64⟩), (0, 1, ⟨3, 32⟩)] := by decide
    rw [h]; simp [evalBiQ, QInt.toReal]; ring

private lemma evalBiQ_hcFPolyQ (k : ℕ) (hk : k = 3 ∨ k = 4 ∨ k = 6 ∨ k = 8)
    {r0 : QInt} (hr0 : r0.valid = true) (a b : ℝ) :
    evalBiQ (hcFPolyQ k r0) a b + (1 : ℝ) / (2 ^ k : ℕ) =
      let f1 := (1 + a + r0.toReal * b) / 2
      let f2 := (1 + a - r0.toReal * b) / 2
      (f1 ^ k + (1 - f1) ^ k + f2 ^ k + (1 - f2) ^ k) / 4 := by
  have hr2v := qPow_valid hr0 2
  have hr2 : (qPow r0 2).toReal = r0.toReal ^ 2 := qPow_toReal hr0 2
  have hqpow : ∀ l : ℕ, (qPow (qPow r0 2) l).toReal = r0.toReal ^ (2 * l) := fun l => by
    rw [qPow_toReal hr2v l, hr2, ← pow_mul]
  have hmul : ∀ (c : ℤ) (den l : ℕ), 0 < den →
      (qMulN (qNorm ⟨c, den⟩) (qPow (qPow r0 2) l)).toReal =
        (c : ℝ) / (den : ℝ) * r0.toReal ^ (2 * l) := fun c den l hd => by
    have hv : (⟨c, den⟩ : QInt).valid = true := (QInt.valid_iff _).mpr hd
    rw [qMulN_toReal (qNorm_valid hv) (qPow_valid hr2v l), qNorm_toReal hv, hqpow l]; rfl
  rcases hk with rfl | rfl | rfl | rfl
  · change evalBiQ [(0, 2, qMulN (qNorm ⟨3, 8⟩) (qPow (qPow r0 2) 1)),
        (2, 0, qMulN (qNorm ⟨3, 8⟩) (qPow (qPow r0 2) 0))] a b + _ = _
    simp only [evalBiQ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hmul _ _ _ (by decide : 0 < 8)]
    norm_num; ring
  · change evalBiQ [(0, 4, qMulN (qNorm ⟨1, 16⟩) (qPow (qPow r0 2) 2)),
        (2, 2, qMulN (qNorm ⟨6, 16⟩) (qPow (qPow r0 2) 1)),
        (4, 0, qMulN (qNorm ⟨1, 16⟩) (qPow (qPow r0 2) 0)),
        (0, 2, qMulN (qNorm ⟨6, 16⟩) (qPow (qPow r0 2) 1)),
        (2, 0, qMulN (qNorm ⟨6, 16⟩) (qPow (qPow r0 2) 0))] a b + _ = _
    simp only [evalBiQ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hmul _ _ _ (by decide : 0 < 16)]
    norm_num; ring
  · change evalBiQ [(0, 6, qMulN (qNorm ⟨1, 64⟩) (qPow (qPow r0 2) 3)),
        (2, 4, qMulN (qNorm ⟨15, 64⟩) (qPow (qPow r0 2) 2)),
        (4, 2, qMulN (qNorm ⟨15, 64⟩) (qPow (qPow r0 2) 1)),
        (6, 0, qMulN (qNorm ⟨1, 64⟩) (qPow (qPow r0 2) 0)),
        (0, 4, qMulN (qNorm ⟨15, 64⟩) (qPow (qPow r0 2) 2)),
        (2, 2, qMulN (qNorm ⟨90, 64⟩) (qPow (qPow r0 2) 1)),
        (4, 0, qMulN (qNorm ⟨15, 64⟩) (qPow (qPow r0 2) 0)),
        (0, 2, qMulN (qNorm ⟨15, 64⟩) (qPow (qPow r0 2) 1)),
        (2, 0, qMulN (qNorm ⟨15, 64⟩) (qPow (qPow r0 2) 0))] a b + _ = _
    simp only [evalBiQ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hmul _ _ _ (by decide : 0 < 64)]
    norm_num; ring
  · change evalBiQ [(0, 8, qMulN (qNorm ⟨1, 256⟩) (qPow (qPow r0 2) 4)),
        (2, 6, qMulN (qNorm ⟨28, 256⟩) (qPow (qPow r0 2) 3)),
        (4, 4, qMulN (qNorm ⟨70, 256⟩) (qPow (qPow r0 2) 2)),
        (6, 2, qMulN (qNorm ⟨28, 256⟩) (qPow (qPow r0 2) 1)),
        (8, 0, qMulN (qNorm ⟨1, 256⟩) (qPow (qPow r0 2) 0)),
        (0, 6, qMulN (qNorm ⟨28, 256⟩) (qPow (qPow r0 2) 3)),
        (2, 4, qMulN (qNorm ⟨420, 256⟩) (qPow (qPow r0 2) 2)),
        (4, 2, qMulN (qNorm ⟨420, 256⟩) (qPow (qPow r0 2) 1)),
        (6, 0, qMulN (qNorm ⟨28, 256⟩) (qPow (qPow r0 2) 0)),
        (0, 4, qMulN (qNorm ⟨70, 256⟩) (qPow (qPow r0 2) 2)),
        (2, 2, qMulN (qNorm ⟨420, 256⟩) (qPow (qPow r0 2) 1)),
        (4, 0, qMulN (qNorm ⟨70, 256⟩) (qPow (qPow r0 2) 0)),
        (0, 2, qMulN (qNorm ⟨28, 256⟩) (qPow (qPow r0 2) 1)),
        (2, 0, qMulN (qNorm ⟨28, 256⟩) (qPow (qPow r0 2) 0))] a b + _ = _
    simp only [evalBiQ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hmul _ _ _ (by decide : 0 < 256)]
    norm_num; ring

/-! ## 3. Soundness of `eqExactPoly` (`h₀..h₄`) -/

lemma Bmem_rw' {b : B} {x y : ℝ} (h : Bmem b x) (heq : x = y) : Bmem b y := heq ▸ h

lemma boxParams_qValid {bp : BoxParams} {r β v : ℝ} (hbp : bp.Sound r β v) :
    (rpToQ bp.rLo).valid = true ∧ (rpToQ bp.rHi).valid = true ∧ (rpToQ bp.r0).valid = true ∧
    (rpToQ bp.bLo).valid = true ∧ (rpToQ bp.bHi).valid = true ∧
    (rpToQ bp.vLo).valid = true ∧ (rpToQ bp.vHi).valid = true ∧
    (rpToQ bp.vLo).toReal ≤ (rpToQ bp.vHi).toReal := by
  have hv := hbp.valid
  unfold BoxParams.valid at hv
  obtain ⟨h0, hv⟩ := Iff.mp YuHalf.Cert.band_eq_true_iff hv
  obtain ⟨h1, hv⟩ := Iff.mp YuHalf.Cert.band_eq_true_iff hv
  obtain ⟨h2, hv⟩ := Iff.mp YuHalf.Cert.band_eq_true_iff hv
  obtain ⟨_, hv⟩ := Iff.mp YuHalf.Cert.band_eq_true_iff hv
  obtain ⟨h4, hv⟩ := Iff.mp YuHalf.Cert.band_eq_true_iff hv
  obtain ⟨h5, hv⟩ := Iff.mp YuHalf.Cert.band_eq_true_iff hv
  obtain ⟨_, hv⟩ := Iff.mp YuHalf.Cert.band_eq_true_iff hv
  obtain ⟨h7, hv⟩ := Iff.mp YuHalf.Cert.band_eq_true_iff hv
  obtain ⟨h8, _⟩ := Iff.mp YuHalf.Cert.band_eq_true_iff hv
  exact ⟨(Base97Sound.qLe_sound h0).2.1, (Base97Sound.qLe_sound h1).2.1,
         (Base97Sound.qLe_sound h2).2.1, (Base97Sound.qLe_sound h4).2.1,
         (Base97Sound.qLe_sound h5).2.1, (Base97Sound.qLe_sound h7).2.1,
         (Base97Sound.qLe_sound h8).2.1, (Base97Sound.qLe_sound h8).2.2⟩

theorem eqExactPoly_sound {bp : BoxParams} {r β v : ℝ} (hbp : bp.Sound r β v)
    {j : ℕ} (hj : j ≤ 4) (st : SrcState) :
    (eqExactPoly bp j st).Sound (fun a b y => eqPolyReal (ratReal bp.r0) st.cReal st.dReal a b y j) := by
  obtain ⟨_, _, hr0v, _, _, _, _, _⟩ := boxParams_qValid hbp
  have hr0r : (rpToQ bp.r0).toReal = ratReal bp.r0 := rfl
  have hcv := srcCQ_valid st; have hcr := srcCQ_toReal st
  interval_cases j <;> unfold eqExactPoly eqPolyReal
  · refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, 1, Bmem_one, fun a b y => ?_⟩
    simp [evalNonConst, evalBiQ, evalUniQ, evalRhcAcc]
  · refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid,
      -st.dReal, Bmem_neg st.Bmem_dB, fun a b y => ?_⟩
    simp [evalNonConst, evalBiQ, evalUniQ, evalRhcAcc]; ring
  · refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, 0, Bmem_zero, fun a b y => ?_⟩
    simp [evalNonConst, evalBiQ, evalUniQ, evalRhcAcc, hcr]; ring
  · refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, 0, Bmem_zero, fun a b y => ?_⟩
    simp [evalNonConst, evalBiQ, evalUniQ, evalRhcAcc, qNeg_toReal, hr0r]; ring
  · refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, 0, Bmem_zero, fun a b y => ?_⟩
    have hr02v := qPow_valid hr0v 2
    have hr03v := qMulN_valid hr02v hr0v
    have hinv3v : (⟨1, 3⟩ : QInt).valid = true := rfl
    have hinv3r : (⟨1, 3⟩ : QInt).toReal = (1 / 3 : ℝ) := by simp [QInt.toReal]
    have hr02r : (qPow (rpToQ bp.r0) 2).toReal = ratReal bp.r0 ^ 2 := by rw [qPow_toReal hr0v 2, hr0r]
    have hr03r : (qMulN (qPow (rpToQ bp.r0) 2) (rpToQ bp.r0)).toReal = ratReal bp.r0 ^ 3 := by
      rw [qMulN_toReal hr02v hr0v, hr02r, hr0r]; ring
    have h1 := qMulN_toReal (qNeg_valid (qMulN_valid hr03v hcv)) hinv3v
    have h2 := qMulN_toReal (qNeg_valid (qMulN_valid hr0v (qSubN_valid QInt.one_valid hr02v))) hinv3v
    unfold evalNonConst evalBiQ evalUniQ evalRhcAcc
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, QInt.zero_toReal,
      h1, h2, qNeg_toReal, qMulN_toReal hr03v hcv, qMulN_toReal hr0v (qSubN_valid QInt.one_valid hr02v),
      qSubN_toReal QInt.one_valid hr02v, QInt.one_toReal, hr02r, hr03r, hr0r, hcr, hinv3r]
    ring

/-! ## 4. Soundness of `rowExactPoly` (All 102 Active Base97 / HC / RHC Rows `0..114`) -/

lemma nat_beq_false' {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

lemma nat_ble_false' {a b : ℕ} (h : ¬(a ≤ b)) : Nat.ble a b = false := by
  cases hb : Nat.ble a b
  · rfl
  · exact absurd (Nat.ble_eq.mp hb) h

private lemma mcCormickQ_spec {bp : BoxParams} {r β v : ℝ} (hbp : bp.Sound r β v) (idx : ℕ) :
    (mcCormickQ bp idx).1.valid = true ∧ (mcCormickQ bp idx).2.1.valid = true ∧
    (mcCormickQ bp idx).2.2.valid = true ∧
    (mcCormickQ bp idx).1.toReal = (mcCormickReal bp idx).1 ∧
    (mcCormickQ bp idx).2.1.toReal = (mcCormickReal bp idx).2.1 ∧
    (mcCormickQ bp idx).2.2.toReal = (mcCormickReal bp idx).2.2 := by
  obtain ⟨_, _, _, hbLo, hbHi, hvLo, hvHi, _⟩ := boxParams_qValid hbp
  rcases idx with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    (unfold mcCormickQ mcCormickReal; simp [hbLo, hbHi, hvLo, hvHi, rpToQ_toReal, QInt.ofInt_valid, QInt.one_valid])

private lemma coupledDY2Q_spec {bp : BoxParams} {r β v : ℝ} (hbp : bp.Sound r β v) (idx : ℕ) :
    (coupledDY2Q bp idx).1.valid = true ∧ (coupledDY2Q bp idx).2.1.valid = true ∧
    (coupledDY2Q bp idx).2.2.valid = true ∧
    (coupledDY2Q bp idx).1.toReal = (coupledDY2Real bp idx).1 ∧
    (coupledDY2Q bp idx).2.1.toReal = (coupledDY2Real bp idx).2.1 ∧
    (coupledDY2Q bp idx).2.2.toReal = (coupledDY2Real bp idx).2.2 := by
  obtain ⟨_, _, _, hbLo, hbHi, hvLo, hvHi, _⟩ := boxParams_qValid hbp
  by_cases h33 : idx ≤ 33
  · interval_cases idx <;>
      (unfold coupledDY2Q coupledDY2Real; simp [hbLo, hbHi, hvLo, hvHi, rpToQ_toReal, QInt.ofInt_valid, QInt.one_valid, QInt.half_valid])
  · obtain ⟨k, rfl⟩ : ∃ k, idx = k + 34 := ⟨idx - 34, by omega⟩
    unfold coupledDY2Q coupledDY2Real; simp [hbHi, hvLo, rpToQ_toReal, QInt.ofInt_valid]

private lemma coupledCY3Q_spec (idx : ℕ) :
    (coupledCY3Q idx).valid = true ∧ (coupledCY3Q idx).toReal = coupledCY3Real idx := by
  by_cases h37 : idx ≤ 37
  · interval_cases idx <;>
      (unfold coupledCY3Q coupledCY3Real; exact ⟨rfl, by simp [QInt.toReal, QInt.one, QInt.half]; try norm_num⟩)
  · obtain ⟨k, rfl⟩ : ∃ k, idx = k + 38 := ⟨idx - 38, by omega⟩
    unfold coupledCY3Q coupledCY3Real; exact ⟨rfl, by simp⟩

private lemma chaosZ3Z5Q_spec (idx : ℕ) :
    (chaosZ3Z5Q idx).1.valid = true ∧ (chaosZ3Z5Q idx).2.valid = true ∧
    (chaosZ3Z5Q idx).1.toReal = (chaosZ3Z5Real idx).1 ∧
    (chaosZ3Z5Q idx).2.toReal = (chaosZ3Z5Real idx).2 := by
  unfold chaosZ3Z5Q chaosZ3Z5Real
  have hd : Nat.div (Nat.sub idx 58) 3 = (idx - 58) / 3 := rfl
  have hm : Nat.mod (Nat.sub idx 58) 3 = (idx - 58) % 3 := rfl
  dsimp only; rw [hd, hm]
  rcases (idx - 58) / 3 with _ | _ | _ <;> rcases (idx - 58) % 3 with _ | _ | _ <;>
    exact ⟨rfl, rfl, by first | exact QInt.half_toReal | exact QInt.one_toReal | (simp [QInt.toReal]; try norm_num),
                     by first | exact QInt.half_toReal | exact QInt.one_toReal | (simp [QInt.toReal]; try norm_num)⟩

private lemma rowExactPoly_sound_0_16 {bp : BoxParams} {r β v : ℝ} {idx : ℕ} (st : SrcState)
    (hbp : bp.Sound r β v) (hallow : isRowAllowed bp idx = true) (h16 : idx ≤ 16) :
    (rowExactPoly bp idx st).Sound
      (fun a b y => rowPolyReal bp idx (ratReal bp.r0) st.cReal st.dReal a b y) := by
  obtain ⟨_, _, hr0v, hbLov, hbHiv, hvLov, hvHiv, _⟩ := boxParams_qValid hbp
  have hcv := srcCQ_valid st; have hdv := srcDQ_valid st
  have hcr := srcCQ_toReal st; have hdr := srcDQ_toReal st
  have hdB := st.Bmem_dB; have hr0B := hbp.r0B_ok
  have hbSumB := Bmem_add hbp.bLoB_ok hbp.bHiB_ok
  have hbmB := Bmem_scalePow2_half hbSumB
  have hcbB : Bmem (B.sub (B.mul (B.add bp.bLoB bp.bHiB) st.dB) (B.mul bp.bLoB bp.bHiB))
      (CB (ratReal bp.bLo) (ratReal bp.bHi) st.dReal) :=
    Bmem_sub (Bmem_mul hbSumB hdB) (Bmem_mul hbp.bLoB_ok hbp.bHiB_ok)
  have hr02v := qPow_valid hr0v 2
  have hr03v := qMulN_valid hr02v hr0v
  have hr02r : (qPow (rpToQ bp.r0) 2).toReal = ratReal bp.r0 ^ 2 := qPow_toReal hr0v 2
  have hr03r : (qMulN (qPow (rpToQ bp.r0) 2) (rpToQ bp.r0)).toReal = ratReal bp.r0 ^ 3 := by
    rw [qMulN_toReal hr02v hr0v, hr02r]; rfl
  interval_cases idx <;> unfold rowExactPoly rowPolyReal <;>
    simp only [hallow, bnot, hbsel_true, ↓reduceIte]
  · simp only [Nat.beq_refl, ↓reduceIte]
    exact ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, st.dReal, hdB,
      fun _ _ _ => by simp [evalNonConst, evalBiQ, evalUniQ, evalRhcAcc]⟩
  · simp only [Nat.beq_refl, Nat.one_ne_zero, ↓reduceIte, Bool.false_eq_true, show Nat.beq 1 0 = false by rfl]
    exact ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, -st.dReal, Bmem_neg hdB,
      fun _ _ _ => by simp [evalNonConst, evalBiQ, evalUniQ, evalRhcAcc]⟩
  · simp only [Nat.beq_refl, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 2 0 = false by rfl, show Nat.beq 2 1 = false by rfl]
    exact ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, 0, Bmem_zero,
      fun _ _ _ => by simp [evalNonConst, evalBiQ, evalUniQ, evalRhcAcc]⟩
  · simp only [Nat.beq_refl, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 3 0 = false by rfl, show Nat.beq 3 1 = false by rfl, show Nat.beq 3 2 = false by rfl]
    exact ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, 0, Bmem_zero,
      fun _ _ _ => by simp [evalNonConst, evalBiQ, evalUniQ, evalRhcAcc]⟩
  · simp only [Nat.beq_refl, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 4 0 = false by rfl, show Nat.beq 4 1 = false by rfl, show Nat.beq 4 2 = false by rfl,
      show Nat.beq 4 3 = false by rfl]
    exact ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, st.dReal, hdB,
      fun _ _ _ => by simp [evalNonConst, evalBiQ, evalUniQ, evalRhcAcc]⟩
  · simp only [Nat.beq_refl, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 5 0 = false by rfl, show Nat.beq 5 1 = false by rfl, show Nat.beq 5 2 = false by rfl,
      show Nat.beq 5 3 = false by rfl, show Nat.beq 5 4 = false by rfl]
    have hc5 := Bmem_mul (Bmem_scalePow2_two hbmB) hdB
    dsimp only [DualPolyAcc.Sound]
    refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid,
      2 * ((ratReal bp.bLo + ratReal bp.bHi) / 2) * st.dReal, hc5,
      fun _ _ _ => by simp [evalNonConst, evalBiQ, evalUniQ, evalRhcAcc]⟩
  · simp only [Nat.beq_refl, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 6 0 = false by rfl, show Nat.beq 6 1 = false by rfl, show Nat.beq 6 2 = false by rfl,
      show Nat.beq 6 3 = false by rfl, show Nat.beq 6 4 = false by rfl, show Nat.beq 6 5 = false by rfl]
    exact ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid,
      -((ratReal bp.bLo + ratReal bp.bHi) * st.dReal),
      Bmem_neg (Bmem_mul hbSumB hdB),
      fun _ _ _ => by simp [evalNonConst, evalBiQ, evalUniQ, evalRhcAcc]; ring⟩
  -- Rows 7..10: McCormick
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 7 0 = false by rfl, show Nat.beq 7 1 = false by rfl, show Nat.beq 7 2 = false by rfl,
      show Nat.beq 7 3 = false by rfl, show Nat.beq 7 4 = false by rfl, show Nat.beq 7 5 = false by rfl,
      show Nat.beq 7 6 = false by rfl, show Nat.ble 7 10 = true by rfl]
    have hq := mcCormickQ_spec hbp 7; have hm := Bmem_mcCormickSpec hbp 7
    refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid,
      (mcCormickReal bp 7).2.2 * ((1 - ratReal bp.r0 ^ 2) * ((mcCormickReal bp 7).2.1 * st.dReal)),
      Bmem_mul hm.2.2 (Bmem_mul (Bmem_sub Bmem_one (Bmem_sq hr0B)) (Bmem_mul hm.2.1 hdB)), fun a b y => ?_⟩
    have homv := qSubN_valid QInt.one_valid hr02v
    unfold evalNonConst evalBiQ evalUniQ evalRhcAcc
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, QInt.zero_toReal,
      qNeg_toReal, qMulN_toReal hq.2.2.1 (qAddN_valid (qMulN_valid hr02v hdv) (qMulN_valid homv hq.1)),
      qAddN_toReal (qMulN_valid hr02v hdv) (qMulN_valid homv hq.1),
      qMulN_toReal hr02v hdv, qMulN_toReal homv hq.1, qSubN_toReal QInt.one_valid hr02v,
      QInt.one_toReal, hr02r, hdr, hq.2.2.2.1, hq.2.2.2.2.2]
    ring
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 8 0 = false by rfl, show Nat.beq 8 1 = false by rfl, show Nat.beq 8 2 = false by rfl,
      show Nat.beq 8 3 = false by rfl, show Nat.beq 8 4 = false by rfl, show Nat.beq 8 5 = false by rfl,
      show Nat.beq 8 6 = false by rfl, show Nat.ble 8 10 = true by rfl]
    have hq := mcCormickQ_spec hbp 8; have hm := Bmem_mcCormickSpec hbp 8
    refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid,
      (mcCormickReal bp 8).2.2 * ((1 - ratReal bp.r0 ^ 2) * ((mcCormickReal bp 8).2.1 * st.dReal)),
      Bmem_mul hm.2.2 (Bmem_mul (Bmem_sub Bmem_one (Bmem_sq hr0B)) (Bmem_mul hm.2.1 hdB)), fun a b y => ?_⟩
    have homv := qSubN_valid QInt.one_valid hr02v
    unfold evalNonConst evalBiQ evalUniQ evalRhcAcc
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, QInt.zero_toReal,
      qNeg_toReal, qMulN_toReal hq.2.2.1 (qAddN_valid (qMulN_valid hr02v hdv) (qMulN_valid homv hq.1)),
      qAddN_toReal (qMulN_valid hr02v hdv) (qMulN_valid homv hq.1),
      qMulN_toReal hr02v hdv, qMulN_toReal homv hq.1, qSubN_toReal QInt.one_valid hr02v,
      QInt.one_toReal, hr02r, hdr, hq.2.2.2.1, hq.2.2.2.2.2]
    ring
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 9 0 = false by rfl, show Nat.beq 9 1 = false by rfl, show Nat.beq 9 2 = false by rfl,
      show Nat.beq 9 3 = false by rfl, show Nat.beq 9 4 = false by rfl, show Nat.beq 9 5 = false by rfl,
      show Nat.beq 9 6 = false by rfl, show Nat.ble 9 10 = true by rfl]
    have hq := mcCormickQ_spec hbp 9; have hm := Bmem_mcCormickSpec hbp 9
    refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid,
      (mcCormickReal bp 9).2.2 * ((1 - ratReal bp.r0 ^ 2) * ((mcCormickReal bp 9).2.1 * st.dReal)),
      Bmem_mul hm.2.2 (Bmem_mul (Bmem_sub Bmem_one (Bmem_sq hr0B)) (Bmem_mul hm.2.1 hdB)), fun a b y => ?_⟩
    have homv := qSubN_valid QInt.one_valid hr02v
    unfold evalNonConst evalBiQ evalUniQ evalRhcAcc
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, QInt.zero_toReal,
      qNeg_toReal, qMulN_toReal hq.2.2.1 (qAddN_valid (qMulN_valid hr02v hdv) (qMulN_valid homv hq.1)),
      qAddN_toReal (qMulN_valid hr02v hdv) (qMulN_valid homv hq.1),
      qMulN_toReal hr02v hdv, qMulN_toReal homv hq.1, qSubN_toReal QInt.one_valid hr02v,
      QInt.one_toReal, hr02r, hdr, hq.2.2.2.1, hq.2.2.2.2.2]
    ring
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 10 0 = false by rfl, show Nat.beq 10 1 = false by rfl, show Nat.beq 10 2 = false by rfl,
      show Nat.beq 10 3 = false by rfl, show Nat.beq 10 4 = false by rfl, show Nat.beq 10 5 = false by rfl,
      show Nat.beq 10 6 = false by rfl, show Nat.ble 10 10 = true by rfl]
    have hq := mcCormickQ_spec hbp 10; have hm := Bmem_mcCormickSpec hbp 10
    refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid,
      (mcCormickReal bp 10).2.2 * ((1 - ratReal bp.r0 ^ 2) * ((mcCormickReal bp 10).2.1 * st.dReal)),
      Bmem_mul hm.2.2 (Bmem_mul (Bmem_sub Bmem_one (Bmem_sq hr0B)) (Bmem_mul hm.2.1 hdB)), fun a b y => ?_⟩
    have homv := qSubN_valid QInt.one_valid hr02v
    unfold evalNonConst evalBiQ evalUniQ evalRhcAcc
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, QInt.zero_toReal,
      qNeg_toReal, qMulN_toReal hq.2.2.1 (qAddN_valid (qMulN_valid hr02v hdv) (qMulN_valid homv hq.1)),
      qAddN_toReal (qMulN_valid hr02v hdv) (qMulN_valid homv hq.1),
      qMulN_toReal hr02v hdv, qMulN_toReal homv hq.1, qSubN_toReal QInt.one_valid hr02v,
      QInt.one_toReal, hr02r, hdr, hq.2.2.2.1, hq.2.2.2.2.2]
    ring
  -- Row 11
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.beq_refl, ↓reduceIte,
      Bool.false_eq_true, show Nat.beq 11 0 = false by rfl, show Nat.beq 11 1 = false by rfl,
      show Nat.beq 11 2 = false by rfl, show Nat.beq 11 3 = false by rfl, show Nat.beq 11 4 = false by rfl,
      show Nat.beq 11 5 = false by rfl, show Nat.beq 11 6 = false by rfl, show Nat.ble 11 10 = false by rfl]
    refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid,
      ratReal bp.r0 ^ 4 * st.dReal,
      Bmem_rw' (Bmem_mul (Bmem_sq (Bmem_sq hr0B)) hdB) (by ring), fun a b y => ?_⟩
    unfold evalNonConst evalBiQ evalUniQ evalRhcAcc
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, QInt.zero_toReal, QInt.one_toReal,
      qNeg_toReal, qMulN_toReal hr02v (qSubN_valid QInt.one_valid hr02v),
      qSubN_toReal QInt.one_valid hr02v, hr02r]
    ring
  -- Row 12
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.beq_refl, ↓reduceIte,
      Bool.false_eq_true, show Nat.beq 12 0 = false by rfl, show Nat.beq 12 1 = false by rfl,
      show Nat.beq 12 2 = false by rfl, show Nat.beq 12 3 = false by rfl, show Nat.beq 12 4 = false by rfl,
      show Nat.beq 12 5 = false by rfl, show Nat.beq 12 6 = false by rfl, show Nat.ble 12 10 = false by rfl,
      show Nat.beq 12 11 = false by rfl]
    refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, 0, Bmem_zero, fun a b y => ?_⟩
    unfold evalNonConst evalBiQ evalUniQ evalRhcAcc
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, QInt.zero_toReal, QInt.one_toReal,
      qNeg_toReal, qMulN_toReal hr02v hcv, qMulN_toReal hr02v (qSubN_valid QInt.one_valid hr0v),
      qSubN_toReal QInt.one_valid hr0v, hr02r, rpToQ_toReal, hcr]
    ring
  -- Row 13
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.beq_refl, ↓reduceIte,
      Bool.false_eq_true, show Nat.beq 13 0 = false by rfl, show Nat.beq 13 1 = false by rfl,
      show Nat.beq 13 2 = false by rfl, show Nat.beq 13 3 = false by rfl, show Nat.beq 13 4 = false by rfl,
      show Nat.beq 13 5 = false by rfl, show Nat.beq 13 6 = false by rfl, show Nat.ble 13 10 = false by rfl,
      show Nat.beq 13 11 = false by rfl, show Nat.beq 13 12 = false by rfl]
    refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid,
      -((1 - ratReal bp.r0) * CB (ratReal bp.bLo) (ratReal bp.bHi) st.dReal),
      Bmem_neg (Bmem_mul (Bmem_sub Bmem_one hr0B) hcbB), fun a b y => ?_⟩
    unfold evalNonConst evalBiQ evalUniQ evalRhcAcc
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, QInt.zero_toReal, QInt.one_toReal,
      qNeg_toReal, qMulN_toReal hr0v hdv, rpToQ_toReal, hdr]
    ring
  -- Row 14
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.beq_refl, ↓reduceIte,
      Bool.false_eq_true, show Nat.beq 14 0 = false by rfl, show Nat.beq 14 1 = false by rfl,
      show Nat.beq 14 2 = false by rfl, show Nat.beq 14 3 = false by rfl, show Nat.beq 14 4 = false by rfl,
      show Nat.beq 14 5 = false by rfl, show Nat.beq 14 6 = false by rfl, show Nat.ble 14 10 = false by rfl,
      show Nat.beq 14 11 = false by rfl, show Nat.beq 14 12 = false by rfl, show Nat.beq 14 13 = false by rfl]
    have hqtrv : (⟨1, 4⟩ : QInt).valid = true := rfl
    have hqtrr : (⟨1, 4⟩ : QInt).toReal = (1 / 4 : ℝ) := by simp [QInt.toReal]
    have hc0 : Bmem (B.scalePow2 (B.sub (B.sub B.one (B.mul bp.r0B (B.sub B.one st.dB)))
          (B.mul (B.sub B.one bp.r0B) (B.add (B.sub B.one (B.scalePow2 st.dB 1))
            (B.sub (B.mul (B.add bp.bLoB bp.bHiB) st.dB) (B.mul bp.bLoB bp.bHiB))))) (-2))
        ((1 - ratReal bp.r0 * (1 - st.dReal) -
          (1 - ratReal bp.r0) * (1 - 2 * st.dReal + CB (ratReal bp.bLo) (ratReal bp.bHi) st.dReal)) / 4) :=
      Bmem_scalePow2_qtr (Bmem_sub (Bmem_sub Bmem_one (Bmem_mul hr0B (Bmem_sub Bmem_one hdB)))
        (Bmem_mul (Bmem_sub Bmem_one hr0B) (Bmem_add (Bmem_sub Bmem_one (Bmem_scalePow2_two hdB)) hcbB)))
    refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, _, hc0, fun a b y => ?_⟩
    have hodv := qSubN_valid QInt.one_valid hdv
    unfold evalNonConst evalBiQ evalUniQ evalRhcAcc
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, QInt.zero_toReal,
      qMulN_toReal hqtrv (qNeg_valid (qMulN_valid hr0v hcv)),
      qMulN_toReal hqtrv (qAddN_valid (QInt.ofInt_valid _) (qMulN_valid hr0v hodv)),
      qAddN_toReal (QInt.ofInt_valid _) (qMulN_valid hr0v hodv), QInt.ofInt_toReal,
      qNeg_toReal, qMulN_toReal hr0v hcv, qMulN_toReal hr0v hodv, qSubN_toReal QInt.one_valid hdv,
      QInt.one_toReal, hqtrr, rpToQ_toReal, hcr, hdr]
    push_cast; ring
  -- Row 15
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.beq_refl, ↓reduceIte,
      Bool.false_eq_true, show Nat.beq 15 0 = false by rfl, show Nat.beq 15 1 = false by rfl,
      show Nat.beq 15 2 = false by rfl, show Nat.beq 15 3 = false by rfl, show Nat.beq 15 4 = false by rfl,
      show Nat.beq 15 5 = false by rfl, show Nat.beq 15 6 = false by rfl, show Nat.ble 15 10 = false by rfl,
      show Nat.beq 15 11 = false by rfl, show Nat.beq 15 12 = false by rfl, show Nat.beq 15 13 = false by rfl,
      show Nat.beq 15 14 = false by rfl]
    refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid,
      -(ratReal bp.r0 ^ 2 * (1 - ratReal bp.r0) * CB (ratReal bp.bLo) (ratReal bp.bHi) st.dReal),
      Bmem_neg (Bmem_mul (Bmem_mul (Bmem_sq hr0B) (Bmem_sub Bmem_one hr0B)) hcbB), fun a b y => ?_⟩
    unfold evalNonConst evalBiQ evalUniQ evalRhcAcc
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, QInt.zero_toReal, QInt.one_toReal,
      qNeg_toReal, qMulN_toReal hr02v hcv, qMulN_toReal hr03v hdv,
      qMulN_toReal hr02v (qSubN_valid QInt.one_valid hr0v), qSubN_toReal QInt.one_valid hr0v,
      hr02r, hr03r, rpToQ_toReal, hcr, hdr]
    ring
  -- Row 16
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.beq_refl, ↓reduceIte,
      Bool.false_eq_true, show Nat.beq 16 0 = false by rfl, show Nat.beq 16 1 = false by rfl,
      show Nat.beq 16 2 = false by rfl, show Nat.beq 16 3 = false by rfl, show Nat.beq 16 4 = false by rfl,
      show Nat.beq 16 5 = false by rfl, show Nat.beq 16 6 = false by rfl, show Nat.ble 16 10 = false by rfl,
      show Nat.beq 16 11 = false by rfl, show Nat.beq 16 12 = false by rfl, show Nat.beq 16 13 = false by rfl,
      show Nat.beq 16 14 = false by rfl, show Nat.beq 16 15 = false by rfl]
    refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid,
      -(ratReal bp.r0 ^ 2 * (1 - ratReal bp.r0 ^ 2) * CB (ratReal bp.bLo) (ratReal bp.bHi) st.dReal),
      Bmem_neg (Bmem_mul (Bmem_mul (Bmem_sq hr0B) (Bmem_sub Bmem_one (Bmem_sq hr0B))) hcbB), fun a b y => ?_⟩
    unfold evalNonConst evalBiQ evalUniQ evalRhcAcc
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, QInt.zero_toReal, QInt.one_toReal,
      qNeg_toReal, qMulN_toReal hr02v (qSubN_valid QInt.one_valid hr02v),
      qSubN_toReal QInt.one_valid hr02v, hr02r]
    ring

private lemma rowExactPoly_sound_17_37 {bp : BoxParams} {r β v : ℝ} {idx : ℕ} (st : SrcState)
    (hbp : bp.Sound r β v) (hallow : isRowAllowed bp idx = true)
    (h17 : 17 ≤ idx) (h37 : idx ≤ 37) :
    (rowExactPoly bp idx st).Sound
      (fun a b y => rowPolyReal bp idx (ratReal bp.r0) st.cReal st.dReal a b y) := by
  obtain ⟨_, _, hr0v, hbLov, hbHiv, hvLov, hvHiv, hvle⟩ := boxParams_qValid hbp
  have hcv := srcCQ_valid st; have hdv := srcDQ_valid st
  have hcr := srcCQ_toReal st; have hdr := srcDQ_toReal st
  have hdB := st.Bmem_dB; have hr0B := hbp.r0B_ok
  have hbSumB := Bmem_add hbp.bLoB_ok hbp.bHiB_ok
  have hvmB := Bmem_scalePow2_half (Bmem_add hbp.vLoB_ok hbp.vHiB_ok)
  have hcbB : Bmem (B.sub (B.mul (B.add bp.bLoB bp.bHiB) st.dB) (B.mul bp.bLoB bp.bHiB))
      (CB (ratReal bp.bLo) (ratReal bp.bHi) st.dReal) :=
    Bmem_sub (Bmem_mul hbSumB hdB) (Bmem_mul hbp.bLoB_ok hbp.bHiB_ok)
  have hvmv := qMulN_valid QInt.half_valid (qAddN_valid hvLov hvHiv)
  have hvmr : (qMulN QInt.half (qAddN (rpToQ bp.vLo) (rpToQ bp.vHi))).toReal =
      (ratReal bp.vLo + ratReal bp.vHi) / 2 := by
    rw [qMulN_toReal QInt.half_valid (qAddN_valid hvLov hvHiv), QInt.half_toReal,
        qAddN_toReal hvLov hvHiv, rpToQ_toReal, rpToQ_toReal]; ring
  have hne : ∀ m, m ≤ 16 → ¬(idx = m) := fun m hm => by omega
  have hle : ∀ m, m ≤ 16 → ¬(idx ≤ m) := fun m hm => by omega
  have hneq : ∀ m, m ≤ 16 → Nat.beq idx m = false := fun m hm => nat_beq_false' (by omega)
  have hble : ∀ m, m ≤ 16 → Nat.ble idx m = false := fun m hm => nat_ble_false' (by omega)
  unfold rowExactPoly rowPolyReal
  simp only [hallow, bnot, hbsel_true]
  simp only [hne 0 (by omega), hneq 0 (by omega), hne 1 (by omega), hneq 1 (by omega),
    hne 2 (by omega), hneq 2 (by omega), hne 3 (by omega), hneq 3 (by omega),
    hne 4 (by omega), hneq 4 (by omega), hne 5 (by omega), hneq 5 (by omega),
    hne 6 (by omega), hneq 6 (by omega), hle 10 (by omega), hble 10 (by omega),
    hne 11 (by omega), hneq 11 (by omega), hne 12 (by omega), hneq 12 (by omega),
    hne 13 (by omega), hneq 13 (by omega), hne 14 (by omega), hneq 14 (by omega),
    hne 15 (by omega), hneq 15 (by omega), hne 16 (by omega), hneq 16 (by omega),
    ↓reduceIte, Bool.false_eq_true]
  by_cases h21 : idx ≤ 21
  · simp only [h21, Nat.ble_eq.mpr h21, ↓reduceIte]
    have hs := (qSecSlope_valid_toReal hvLov hvHiv hvle (idx - 15)).2
    have hdf : (dfactOddNat (idx - 15) : ℝ) = Rows.dfactOdd (idx - 15) := by
      have hj : 2 ≤ idx - 15 ∧ idx - 15 ≤ 6 := by omega
      obtain ⟨h2, h6⟩ := hj
      interval_cases (idx - 15) <;> simp [dfactOddNat, Rows.dfactOdd]
    refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, 0, Bmem_zero, fun a b y => ?_⟩
    unfold evalNonConst evalBiQ evalUniQ evalRhcAcc
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, QInt.zero_toReal,
      qNeg_toReal, hs, rpToQ_toReal, Nat.sub_eq, Nat.mul_eq]
    simp only [QInt.toReal]
    rw [hdf]; push_cast; ring
  have h21b := nat_ble_false' h21
  by_cases h22 : idx = 22
  · subst h22; simp only [h21, h21b, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true]
    refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, 0, Bmem_zero, fun a b y => ?_⟩
    unfold evalNonConst evalBiQ evalUniQ evalRhcAcc
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, QInt.zero_toReal,
      qSubN_toReal (qMulN_valid (QInt.ofInt_valid _) hvmv) (qMulN_valid (QInt.ofInt_valid _) (qPow_valid hbHiv 2)),
      qMulN_toReal (QInt.ofInt_valid _) hvmv, qMulN_toReal (QInt.ofInt_valid _) (qPow_valid hbHiv 2),
      QInt.ofInt_toReal, qPow_toReal hbHiv 2, hvmr, rpToQ_toReal]
    push_cast; ring
  have h22b := nat_beq_false' h22
  by_cases h23 : idx = 23
  · subst h23; simp only [h21, h21b, h22, h22b, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true]
    refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, 0, Bmem_zero, fun a b y => ?_⟩
    unfold evalNonConst evalBiQ evalUniQ evalRhcAcc
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, QInt.zero_toReal,
      qMulN_toReal (QInt.ofInt_valid _) hvmv, QInt.ofInt_toReal, hvmr]
    push_cast; ring
  have h23b := nat_beq_false' h23
  by_cases h24 : idx = 24
  · subst h24; simp only [h21, h21b, h22, h22b, h23, h23b, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true]
    obtain ⟨hs3v, hs3r⟩ := qSecSlope_valid_toReal hvLov hvHiv hvle 3
    refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, 0, Bmem_zero, fun a b y => ?_⟩
    unfold evalNonConst evalBiQ evalUniQ evalRhcAcc
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, QInt.zero_toReal,
      qNeg_toReal, qMulN_toReal (QInt.ofInt_valid _) hs3v, QInt.ofInt_toReal, hs3r, rpToQ_toReal]
    simp only [QInt.toReal]
    push_cast; ring
  have h24b := nat_beq_false' h24
  by_cases h25 : idx = 25
  · subst h25; simp only [h21, h21b, h22, h22b, h23, h23b, h24, h24b, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true]
    obtain ⟨hs2v, hs2r⟩ := qSecSlope_valid_toReal hvLov hvHiv hvle 2
    have h85v : (⟨8, 5⟩ : QInt).valid = true := rfl
    have h85r : (⟨8, 5⟩ : QInt).toReal = (8 / 5 : ℝ) := by simp [QInt.toReal]
    have h15ne : (QInt.ofInt 15).n ≠ 0 := by decide
    refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, 0, Bmem_zero, fun a b y => ?_⟩
    unfold evalNonConst evalBiQ evalUniQ evalRhcAcc
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, QInt.zero_toReal,
      qSubN_toReal (qMulN_valid (QInt.ofInt_valid _) (qPow_valid hvmv 2))
        (qMulN_valid (qMulN_valid h85v (qPow_valid hbHiv 2)) hs2v),
      qMulN_toReal (QInt.ofInt_valid _) (qPow_valid hvmv 2),
      qMulN_toReal (qMulN_valid h85v (qPow_valid hbHiv 2)) hs2v,
      qMulN_toReal h85v (qPow_valid hbHiv 2),
      qDivN_toReal (qSubN_valid (qMulN_valid (QInt.ofInt_valid _) (qPow_valid hbLov 2))
        (qMulN_valid (QInt.ofInt_valid _) hvHiv)) (QInt.ofInt_valid _) h15ne,
      qSubN_toReal (qMulN_valid (QInt.ofInt_valid _) (qPow_valid hbLov 2))
        (qMulN_valid (QInt.ofInt_valid _) hvHiv),
      qMulN_toReal (QInt.ofInt_valid _) (qPow_valid hbLov 2),
      qMulN_toReal (QInt.ofInt_valid _) hvHiv,
      qPow_toReal hvmv 2, qPow_toReal hbHiv 2, qPow_toReal hbLov 2,
      QInt.ofInt_toReal, h85r, hvmr, hs2r, rpToQ_toReal]
    simp only [QInt.toReal]; push_cast; ring
  have h25b := nat_beq_false' h25
  by_cases h33 : idx ≤ 33
  · simp only [h21, h21b, h22, h22b, h23, h23b, h24, h24b, h25, h25b, h33, Nat.ble_eq.mpr h33,
      ↓reduceIte, Bool.false_eq_true]
    have hq := coupledDY2Q_spec hbp idx; have hm := Bmem_coupledDY2Spec hbp idx
    have hkB := Bmem_mul (Bmem_powNat hr0B 3) (Bmem_sub Bmem_one hr0B)
    have hc0B := Bmem_sub (Bmem_neg (Bmem_mul (Bmem_sub Bmem_one hr0B) hcbB))
      (Bmem_mul hkB (Bmem_add (Bmem_mul (Bmem_scalePow2_two hm.1)
        (Bmem_sub (Bmem_mul hm.2.1 hm.2.2) (Bmem_mul hm.2.2 hdB))) (Bmem_mul (Bmem_sq hm.1) (Bmem_sq hvmB))))
    refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, _, hc0B, fun a b y => ?_⟩
    have hkv := qMulN_valid (qPow_valid hr0v 3) (qSubN_valid QInt.one_valid hr0v)
    have hkr : (qMulN (qPow (rpToQ bp.r0) 3) (qSubN QInt.one (rpToQ bp.r0))).toReal =
        ratReal bp.r0 ^ 3 * (1 - ratReal bp.r0) := by
      rw [qMulN_toReal (qPow_valid hr0v 3) (qSubN_valid QInt.one_valid hr0v),
          qPow_toReal hr0v 3, qSubN_toReal QInt.one_valid hr0v, QInt.one_toReal, rpToQ_toReal]
    have hz2v := qPow_valid hq.1 2
    have hz2r : (qPow (coupledDY2Q bp idx).1 2).toReal = (coupledDY2Real bp idx).1 ^ 2 := by
      rw [qPow_toReal hq.1 2, hq.2.2.2.1]
    unfold evalNonConst evalBiQ evalUniQ evalRhcAcc
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, QInt.zero_toReal, QInt.one_toReal,
      qNeg_toReal, qMulN_toReal hr0v hdv,
      qMulN_toReal hkv (qSubN_valid (qMulN_valid (qMulN_valid (QInt.ofInt_valid _) hq.1) (qSubN_valid hdv hq.2.1))
        (qMulN_valid (qMulN_valid (QInt.ofInt_valid _) hz2v) hvmv)),
      qSubN_toReal (qMulN_valid (qMulN_valid (QInt.ofInt_valid _) hq.1) (qSubN_valid hdv hq.2.1))
        (qMulN_valid (qMulN_valid (QInt.ofInt_valid _) hz2v) hvmv),
      qMulN_toReal (qMulN_valid (QInt.ofInt_valid _) hq.1) (qSubN_valid hdv hq.2.1),
      qMulN_toReal (qMulN_valid (QInt.ofInt_valid _) hz2v) hvmv,
      qMulN_toReal (QInt.ofInt_valid _) hq.1, qMulN_toReal (QInt.ofInt_valid _) hz2v,
      qSubN_toReal hdv hq.2.1, qMulN_toReal hkv hz2v,
      QInt.ofInt_toReal, hkr, hz2r, hvmr, hq.2.2.2.1, hq.2.2.2.2.1, rpToQ_toReal, hdr]
    push_cast; ring
  have h33b := nat_ble_false' h33
  simp only [h21, h21b, h22, h22b, h23, h23b, h24, h24b, h25, h25b, h33, h33b, h37,
    Nat.ble_eq.mpr h37, ↓reduceIte, Bool.false_eq_true]
  obtain ⟨hzv, hzr⟩ := coupledCY3Q_spec idx
  have hzB := Bmem_coupledCY3Z idx
  have hkB := Bmem_mul (Bmem_powNat hr0B 5) (Bmem_sub Bmem_one hr0B)
  have hi3B := (secPowB_sound hbp 3).2
  have hc0B := Bmem_neg (Bmem_mul (Bmem_mul hkB (Bmem_sq hzB))
    (Bmem_mul (Bmem_rw' (Bmem_ofRat 3 2) (by norm_num : ((3 : ℤ) : ℝ) / (2 : ℕ) = 3 / 2)) hi3B))
  refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, _, hc0B, fun a b y => ?_⟩
  have hr02v := qPow_valid hr0v 2
  have hkv := qMulN_valid (qPow_valid hr0v 5) (qSubN_valid QInt.one_valid hr0v)
  have hz2v := qPow_valid hzv 2
  obtain ⟨hs3v, hs3r⟩ := qSecSlope_valid_toReal hvLov hvHiv hvle 3
  have h32v : (⟨3, 2⟩ : QInt).valid = true := rfl
  have h94v : (⟨9, 4⟩ : QInt).valid = true := rfl
  have h34v : (⟨3, 4⟩ : QInt).valid = true := rfl
  have h32r : (⟨3, 2⟩ : QInt).toReal = 3 / 2 := by simp [QInt.toReal]
  have h94r : (⟨9, 4⟩ : QInt).toReal = 9 / 4 := by simp [QInt.toReal]
  have h34r : (⟨3, 4⟩ : QInt).toReal = 3 / 4 := by simp [QInt.toReal]
  have hr02r : (qPow (rpToQ bp.r0) 2).toReal = ratReal bp.r0 ^ 2 := qPow_toReal hr0v 2
  have hkr : (qMulN (qPow (rpToQ bp.r0) 5) (qSubN QInt.one (rpToQ bp.r0))).toReal =
      ratReal bp.r0 ^ 5 * (1 - ratReal bp.r0) := by
    rw [qMulN_toReal (qPow_valid hr0v 5) (qSubN_valid QInt.one_valid hr0v),
        qPow_toReal hr0v 5, qSubN_toReal QInt.one_valid hr0v, QInt.one_toReal, rpToQ_toReal]
  have hz2r : (qPow (coupledCY3Q idx) 2).toReal = coupledCY3Real idx ^ 2 := by
    rw [qPow_toReal hzv 2, hzr]
  unfold evalNonConst evalBiQ evalUniQ evalRhcAcc
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, QInt.zero_toReal, QInt.one_toReal,
    qNeg_toReal, qMulN_toReal hr02v hcv,
    qSubN_toReal (qNeg_valid (qMulN_valid hr02v (qSubN_valid QInt.one_valid hr0v)))
      (qMulN_valid (qMulN_valid hkv hz2v) (qMulN_valid h32v hs3v)),
    qMulN_toReal hr02v (qSubN_valid QInt.one_valid hr0v), qSubN_toReal QInt.one_valid hr0v,
    qMulN_toReal (qMulN_valid hkv hz2v) (qMulN_valid h32v hs3v),
    qMulN_toReal hkv hz2v, qMulN_toReal h32v hs3v,
    qMulN_toReal hkv (qMulN_valid (qMulN_valid (QInt.ofInt_valid _) hzv) hcv),
    qMulN_toReal (qMulN_valid (QInt.ofInt_valid _) hzv) hcv,
    qMulN_toReal (QInt.ofInt_valid _) hzv,
    qMulN_toReal hkv (qAddN_valid (qMulN_valid (QInt.ofInt_valid _) hzv) (qMulN_valid hz2v (qMulN_valid h94v hvLov))),
    qAddN_toReal (qMulN_valid (QInt.ofInt_valid _) hzv) (qMulN_valid hz2v (qMulN_valid h94v hvLov)),
    qMulN_toReal hz2v (qMulN_valid h94v hvLov), qMulN_toReal h94v hvLov,
    qMulN_toReal (qMulN_valid hkv hz2v) h34v,
    QInt.ofInt_toReal, hr02r, hkr, hz2r, hzr, hs3r, h32r, h94r, h34r, rpToQ_toReal, hcr]
  push_cast; ring

private lemma rowExactPoly_sound_40_66 {bp : BoxParams} {r β v : ℝ} {idx : ℕ} (st : SrcState)
    (hbp : bp.Sound r β v) (hallow : isRowAllowed bp idx = true)
    (h40 : 40 ≤ idx) (h66 : idx ≤ 66) :
    (rowExactPoly bp idx st).Sound
      (fun a b y => rowPolyReal bp idx (ratReal bp.r0) st.cReal st.dReal a b y) := by
  obtain ⟨_, _, hr0v, hbLov, hbHiv, hvLov, hvHiv, hvle⟩ := boxParams_qValid hbp
  have hcv := srcCQ_valid st; have hdv := srcDQ_valid st
  have hcr := srcCQ_toReal st; have hdr := srcDQ_toReal st
  have hdB := st.Bmem_dB; have hr0B := hbp.r0B_ok
  have hbmv := qMulN_valid QInt.half_valid (qAddN_valid hbLov hbHiv)
  have hbmr : (qMulN QInt.half (qAddN (rpToQ bp.bLo) (rpToQ bp.bHi))).toReal =
      (ratReal bp.bLo + ratReal bp.bHi) / 2 := by
    rw [qMulN_toReal QInt.half_valid (qAddN_valid hbLov hbHiv), QInt.half_toReal,
        qAddN_toReal hbLov hbHiv, rpToQ_toReal, rpToQ_toReal]; ring
  have hvmv := qMulN_valid QInt.half_valid (qAddN_valid hvLov hvHiv)
  have hvmr : (qMulN QInt.half (qAddN (rpToQ bp.vLo) (rpToQ bp.vHi))).toReal =
      (ratReal bp.vLo + ratReal bp.vHi) / 2 := by
    rw [qMulN_toReal QInt.half_valid (qAddN_valid hvLov hvHiv), QInt.half_toReal,
        qAddN_toReal hvLov hvHiv, rpToQ_toReal, rpToQ_toReal]; ring
  have hne : ∀ m, m < 40 → ¬(idx = m) := fun m hm => by omega
  have hle : ∀ m, m < 40 → ¬(idx ≤ m) := fun m hm => by omega
  have hlt : ¬(idx < 40) := by omega
  have hneq : ∀ m, m < 40 → Nat.beq idx m = false := fun m hm => nat_beq_false' (by omega)
  have hble : ∀ m, m < 40 → Nat.ble idx m = false := fun m hm => nat_ble_false' (by omega)
  unfold rowExactPoly rowPolyReal
  simp only [hallow, bnot, hbsel_true]
  simp only [hne 0 (by omega), hneq 0 (by omega), hne 1 (by omega), hneq 1 (by omega),
    hne 2 (by omega), hneq 2 (by omega), hne 3 (by omega), hneq 3 (by omega),
    hne 4 (by omega), hneq 4 (by omega), hne 5 (by omega), hneq 5 (by omega),
    hne 6 (by omega), hneq 6 (by omega), hle 10 (by omega), hble 10 (by omega),
    hne 11 (by omega), hneq 11 (by omega), hne 12 (by omega), hneq 12 (by omega),
    hne 13 (by omega), hneq 13 (by omega), hne 14 (by omega), hneq 14 (by omega),
    hne 15 (by omega), hneq 15 (by omega), hne 16 (by omega), hneq 16 (by omega),
    hle 21 (by omega), hble 21 (by omega), hne 22 (by omega), hneq 22 (by omega),
    hne 23 (by omega), hneq 23 (by omega), hne 24 (by omega), hneq 24 (by omega),
    hne 25 (by omega), hneq 25 (by omega), hle 33 (by omega), hble 33 (by omega),
    hle 37 (by omega), hble 37 (by omega), hlt, ↓reduceIte, Bool.false_eq_true]
  by_cases h49 : idx ≤ 49
  · simp only [h49, Nat.ble_eq.mpr h49, ↓reduceIte]
    have hk_cases : hc40K ((idx - 40) / 2) = 2 ∨ hc40K ((idx - 40) / 2) = 3 ∨
        hc40K ((idx - 40) / 2) = 4 ∨ hc40K ((idx - 40) / 2) = 6 ∨ hc40K ((idx - 40) / 2) = 8 := by
      have : (idx - 40) / 2 ≤ 4 := by omega
      interval_cases ((idx - 40) / 2) <;> simp [hc40K]
    have hk1 : 1 ≤ hc40K ((idx - 40) / 2) := by rcases hk_cases with h | h | h | h | h <;> omega
    have he := Bmem_hcExpB hbp hk1
    have hdiv : Nat.div (Nat.sub idx 40) 2 = (idx - 40) / 2 := rfl
    have hmod : Nat.mod (Nat.sub idx 40) 2 = (idx - 40) % 2 := rfl
    by_cases hpar : (idx - 40) % 2 = 0
    · have hparB : Nat.beq (Nat.mod (Nat.sub idx 40) 2) 0 = true := by rw [hmod, hpar]; rfl
      simp only [hpar, hparB, ↓reduceIte, hdiv]
      have hm := (secLinB_sound hbp
        (Bmem_rpow01Ball (Bmem_scalePow2_half (Bmem_sub Bmem_one hbp.bLoB_ok)) he)
        (Bmem_rpow01Ball (Bmem_scalePow2_half (Bmem_sub Bmem_one hbp.bHiB_ok)) he)).1
      have hc0 := Bmem_sub (Bmem_ofRat 1 (Nat.pow 2 (hc40K ((idx - 40) / 2)))) (Bmem_mul hm hdB)
      refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, _, hc0, fun a b y => ?_⟩
      unfold evalNonConst evalUniQ evalRhcAcc
      simp only [List.map_nil, List.sum_nil, mul_zero, add_zero, zero_mul, sub_zero, QInt.zero_toReal,
        Nat.pow_eq]
      have hbi := evalBiQ_hcUVPolyQ_u (hc40K ((idx - 40) / 2)) hk_cases a b
      push_cast at hbi ⊢; linarith
    · have hparB : Nat.beq (Nat.mod (Nat.sub idx 40) 2) 0 = false := by rw [hmod]; exact nat_beq_false' hpar
      simp only [hpar, hparB, ↓reduceIte, Bool.false_eq_true, hdiv]
      have hm := (secLinB_sound hbp (Bmem_rpow01Ball hbp.bLoB_ok he) (Bmem_rpow01Ball hbp.bHiB_ok he)).1
      refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, _, Bmem_neg (Bmem_mul hm hdB),
        fun a b y => ?_⟩
      simp [evalNonConst, evalBiQ, evalUniQ, evalRhcAcc]; ring
  have h49b := nat_ble_false' h49
  by_cases h50 : idx = 50
  · subst h50; simp only [h49, h49b, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true]
    have hr02v := qPow_valid hr0v 2; have hr03v := qMulN_valid hr02v hr0v
    have hr05v := qMulN_valid hr03v hr02v; have hom2v := qSubN_valid QInt.one_valid hr02v
    have hkv := qMulN_valid hr03v hom2v
    have hinv15v : (⟨1, 15⟩ : QInt).valid = true := rfl
    have h52v : (⟨5, 2⟩ : QInt).valid = true := rfl
    have hinv15r : (⟨1, 15⟩ : QInt).toReal = 1 / 15 := by simp [QInt.toReal]
    have h52r : (⟨5, 2⟩ : QInt).toReal = 5 / 2 := by simp [QInt.toReal]
    obtain ⟨hs3v, hs3r⟩ := qSecSlope_valid_toReal hvLov hvHiv hvle 3
    have hr02r : (qPow (rpToQ bp.r0) 2).toReal = ratReal bp.r0 ^ 2 := qPow_toReal hr0v 2
    have hr03r : (qMulN (qPow (rpToQ bp.r0) 2) (rpToQ bp.r0)).toReal = ratReal bp.r0 ^ 3 := by
      rw [qMulN_toReal hr02v hr0v, hr02r]; rfl
    have hr05r : (qMulN (qMulN (qPow (rpToQ bp.r0) 2) (rpToQ bp.r0)) (qPow (rpToQ bp.r0) 2)).toReal =
        ratReal bp.r0 ^ 5 := by rw [qMulN_toReal hr03v hr02v, hr03r, hr02r]; ring
    have hom2r : (qSubN QInt.one (qPow (rpToQ bp.r0) 2)).toReal = 1 - ratReal bp.r0 ^ 2 := by
      rw [qSubN_toReal QInt.one_valid hr02v, QInt.one_toReal, hr02r]
    have hkr : (qMulN (qMulN (qPow (rpToQ bp.r0) 2) (rpToQ bp.r0))
        (qSubN QInt.one (qPow (rpToQ bp.r0) 2))).toReal = ratReal bp.r0 ^ 3 * (1 - ratReal bp.r0 ^ 2) := by
      rw [qMulN_toReal hr03v hom2v, hr03r, hom2r]
    refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, 0, Bmem_zero, fun a b y => ?_⟩
    unfold evalNonConst evalBiQ evalUniQ evalRhcAcc
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, QInt.zero_toReal,
      qNeg_toReal, qMulN_toReal hkv hs3v,
      qMulN_toReal hinv15v (qNeg_valid (qMulN_valid (qMulN_valid (QInt.ofInt_valid _) hkv) (qMulN_valid hvmv hcv))),
      qMulN_toReal (qMulN_valid (QInt.ofInt_valid _) hkv) (qMulN_valid hvmv hcv),
      qMulN_toReal (QInt.ofInt_valid _) hkv, qMulN_toReal hvmv hcv,
      qMulN_toReal hinv15v (qMulN_valid (qMulN_valid h52v hkv) hvmv),
      qMulN_toReal (qMulN_valid h52v hkv) hvmv, qMulN_toReal h52v hkv,
      qMulN_toReal hinv15v (qNeg_valid (qMulN_valid hr05v hcv)), qMulN_toReal hr05v hcv,
      qMulN_toReal hinv15v (qNeg_valid (qMulN_valid QInt.half_valid (qMulN_valid (qMulN_valid hr0v hom2v)
        (qSubN_valid (QInt.ofInt_valid _) (qMulN_valid (QInt.ofInt_valid _) hr02v))))),
      qMulN_toReal QInt.half_valid (qMulN_valid (qMulN_valid hr0v hom2v)
        (qSubN_valid (QInt.ofInt_valid _) (qMulN_valid (QInt.ofInt_valid _) hr02v))),
      qMulN_toReal (qMulN_valid hr0v hom2v) (qSubN_valid (QInt.ofInt_valid _) (qMulN_valid (QInt.ofInt_valid _) hr02v)),
      qMulN_toReal hr0v hom2v, qSubN_toReal (QInt.ofInt_valid _) (qMulN_valid (QInt.ofInt_valid _) hr02v),
      qMulN_toReal (QInt.ofInt_valid _) hr02v,
      QInt.half_toReal, QInt.ofInt_toReal, hinv15r, h52r, hkr, hr02r, hr05r, hom2r, hvmr, hs3r, rpToQ_toReal, hcr]
    push_cast; ring
  have h50b := nat_beq_false' h50
  by_cases h51 : idx = 51
  · subst h51; simp only [h49, h49b, h50, h50b, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true]
    have hr02v := qPow_valid hr0v 2; have hr03v := qMulN_valid hr02v hr0v
    have hr05v := qMulN_valid hr03v hr02v; have hom2v := qSubN_valid QInt.one_valid hr02v
    have hkv := qMulN_valid hr03v hom2v
    have hinv15v : (⟨1, 15⟩ : QInt).valid = true := rfl
    have h52v : (⟨5, 2⟩ : QInt).valid = true := rfl
    have hinv15r : (⟨1, 15⟩ : QInt).toReal = 1 / 15 := by simp [QInt.toReal]
    have h52r : (⟨5, 2⟩ : QInt).toReal = 5 / 2 := by simp [QInt.toReal]
    have hr02r : (qPow (rpToQ bp.r0) 2).toReal = ratReal bp.r0 ^ 2 := qPow_toReal hr0v 2
    have hr03r : (qMulN (qPow (rpToQ bp.r0) 2) (rpToQ bp.r0)).toReal = ratReal bp.r0 ^ 3 := by
      rw [qMulN_toReal hr02v hr0v, hr02r]; rfl
    have hr05r : (qMulN (qMulN (qPow (rpToQ bp.r0) 2) (rpToQ bp.r0)) (qPow (rpToQ bp.r0) 2)).toReal =
        ratReal bp.r0 ^ 5 := by rw [qMulN_toReal hr03v hr02v, hr03r, hr02r]; ring
    have hom2r : (qSubN QInt.one (qPow (rpToQ bp.r0) 2)).toReal = 1 - ratReal bp.r0 ^ 2 := by
      rw [qSubN_toReal QInt.one_valid hr02v, QInt.one_toReal, hr02r]
    have hkr : (qMulN (qMulN (qPow (rpToQ bp.r0) 2) (rpToQ bp.r0))
        (qSubN QInt.one (qPow (rpToQ bp.r0) 2))).toReal = ratReal bp.r0 ^ 3 * (1 - ratReal bp.r0 ^ 2) := by
      rw [qMulN_toReal hr03v hom2v, hr03r, hom2r]
    refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, 0, Bmem_zero, fun a b y => ?_⟩
    unfold evalNonConst evalBiQ evalUniQ evalRhcAcc
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, QInt.zero_toReal,
      qNeg_toReal, qMulN_toReal (QInt.ofInt_valid _) (qMulN_valid hkv (qPow_valid hvmv 2)),
      qMulN_toReal hkv (qPow_valid hvmv 2), qPow_toReal hvmv 2,
      qMulN_toReal hinv15v (qMulN_valid (qMulN_valid (QInt.ofInt_valid _) hkv) (qMulN_valid hvmv hcv)),
      qMulN_toReal (qMulN_valid (QInt.ofInt_valid _) hkv) (qMulN_valid hvmv hcv),
      qMulN_toReal (QInt.ofInt_valid _) hkv, qMulN_toReal hvmv hcv,
      qMulN_toReal hinv15v (qNeg_valid (qMulN_valid (qMulN_valid h52v hkv) hvmv)),
      qMulN_toReal (qMulN_valid h52v hkv) hvmv, qMulN_toReal h52v hkv,
      qMulN_toReal hinv15v (qMulN_valid hr05v hcv), qMulN_toReal hr05v hcv,
      qMulN_toReal hinv15v (qMulN_valid QInt.half_valid (qMulN_valid (qMulN_valid hr0v hom2v)
        (qSubN_valid (QInt.ofInt_valid _) (qMulN_valid (QInt.ofInt_valid _) hr02v)))),
      qMulN_toReal QInt.half_valid (qMulN_valid (qMulN_valid hr0v hom2v)
        (qSubN_valid (QInt.ofInt_valid _) (qMulN_valid (QInt.ofInt_valid _) hr02v))),
      qMulN_toReal (qMulN_valid hr0v hom2v) (qSubN_valid (QInt.ofInt_valid _) (qMulN_valid (QInt.ofInt_valid _) hr02v)),
      qMulN_toReal hr0v hom2v, qSubN_toReal (QInt.ofInt_valid _) (qMulN_valid (QInt.ofInt_valid _) hr02v),
      qMulN_toReal (QInt.ofInt_valid _) hr02v,
      QInt.half_toReal, QInt.ofInt_toReal, hinv15r, h52r, hkr, hr02r, hr05r, hom2r, hvmr, rpToQ_toReal, hcr]
    push_cast; ring
  have h51b := nat_beq_false' h51
  by_cases h52 : idx = 52
  · subst h52; simp only [h49, h49b, h50, h50b, h51, h51b, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true]
    have hr02v := qPow_valid hr0v 2; have hr04v := qPow_valid hr02v 2
    have hom2v := qSubN_valid QInt.one_valid hr02v; have hk2v := qMulN_valid hr02v hom2v
    have hhsv := qMulN_valid hom2v (qSubN_valid QInt.one_valid (qMulN_valid (QInt.ofInt_valid 3) hr02v))
    have hinv3v : (⟨1, 3⟩ : QInt).valid = true := rfl
    have hinv3r : (⟨1, 3⟩ : QInt).toReal = 1 / 3 := by simp [QInt.toReal]
    obtain ⟨hs2v, hs2r⟩ := qSecSlope_valid_toReal hvLov hvHiv hvle 2
    have hr02r : (qPow (rpToQ bp.r0) 2).toReal = ratReal bp.r0 ^ 2 := qPow_toReal hr0v 2
    have hr04r : (qPow (qPow (rpToQ bp.r0) 2) 2).toReal = ratReal bp.r0 ^ 4 := by rw [qPow_toReal hr02v 2, hr02r]; ring
    have hom2r : (qSubN QInt.one (qPow (rpToQ bp.r0) 2)).toReal = 1 - ratReal bp.r0 ^ 2 := by
      rw [qSubN_toReal QInt.one_valid hr02v, QInt.one_toReal, hr02r]
    have hk2r : (qMulN (qPow (rpToQ bp.r0) 2) (qSubN QInt.one (qPow (rpToQ bp.r0) 2))).toReal =
        ratReal bp.r0 ^ 2 * (1 - ratReal bp.r0 ^ 2) := by rw [qMulN_toReal hr02v hom2v, hr02r, hom2r]
    have hhsr : (qMulN (qSubN QInt.one (qPow (rpToQ bp.r0) 2))
        (qSubN QInt.one (qMulN (QInt.ofInt 3) (qPow (rpToQ bp.r0) 2)))).toReal =
        (1 - ratReal bp.r0 ^ 2) * (1 - 3 * ratReal bp.r0 ^ 2) := by
      rw [qMulN_toReal hom2v (qSubN_valid QInt.one_valid (qMulN_valid (QInt.ofInt_valid _) hr02v)),
          hom2r, qSubN_toReal QInt.one_valid (qMulN_valid (QInt.ofInt_valid _) hr02v), QInt.one_toReal,
          qMulN_toReal (QInt.ofInt_valid _) hr02v, QInt.ofInt_toReal, hr02r]; push_cast; ring
    refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, 0, Bmem_zero, fun a b y => ?_⟩
    unfold evalNonConst evalBiQ evalUniQ evalRhcAcc
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, QInt.zero_toReal,
      qMulN_toReal hinv3v (qSubN_valid (qNeg_valid (qMulN_valid (QInt.ofInt_valid _) (qMulN_valid hk2v (qMulN_valid hvmv hdv))))
        (qMulN_valid (QInt.ofInt_valid _) (qMulN_valid hk2v (qMulN_valid hbHiv hs2v)))),
      qSubN_toReal (qNeg_valid (qMulN_valid (QInt.ofInt_valid _) (qMulN_valid hk2v (qMulN_valid hvmv hdv))))
        (qMulN_valid (QInt.ofInt_valid _) (qMulN_valid hk2v (qMulN_valid hbHiv hs2v))),
      qNeg_toReal, qMulN_toReal (QInt.ofInt_valid _) (qMulN_valid hk2v (qMulN_valid hvmv hdv)),
      qMulN_toReal hk2v (qMulN_valid hvmv hdv), qMulN_toReal hvmv hdv,
      qMulN_toReal (QInt.ofInt_valid _) (qMulN_valid hk2v (qMulN_valid hbHiv hs2v)),
      qMulN_toReal hk2v (qMulN_valid hbHiv hs2v), qMulN_toReal hbHiv hs2v,
      qMulN_toReal hinv3v (qSubN_valid (qNeg_valid (qMulN_valid hr04v hdv)) (qMulN_valid hbmv hhsv)),
      qSubN_toReal (qNeg_valid (qMulN_valid hr04v hdv)) (qMulN_valid hbmv hhsv),
      qMulN_toReal hr04v hdv, qMulN_toReal hbmv hhsv,
      QInt.ofInt_toReal, hinv3r, hk2r, hr04r, hhsr, hbmr, hvmr, hs2r, rpToQ_toReal, hdr]
    push_cast; ring
  have h52b := nat_beq_false' h52
  by_cases h53 : idx = 53
  · subst h53; simp only [h49, h49b, h50, h50b, h51, h51b, h52, h52b, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true]
    have hr02v := qPow_valid hr0v 2; have hr04v := qPow_valid hr02v 2
    have hom2v := qSubN_valid QInt.one_valid hr02v; have hk2v := qMulN_valid hr02v hom2v
    have hhsv := qMulN_valid hom2v (qSubN_valid QInt.one_valid (qMulN_valid (QInt.ofInt_valid 3) hr02v))
    have hinv3v : (⟨1, 3⟩ : QInt).valid = true := rfl
    have hinv3r : (⟨1, 3⟩ : QInt).toReal = 1 / 3 := by simp [QInt.toReal]
    have hr02r : (qPow (rpToQ bp.r0) 2).toReal = ratReal bp.r0 ^ 2 := qPow_toReal hr0v 2
    have hr04r : (qPow (qPow (rpToQ bp.r0) 2) 2).toReal = ratReal bp.r0 ^ 4 := by rw [qPow_toReal hr02v 2, hr02r]; ring
    have hom2r : (qSubN QInt.one (qPow (rpToQ bp.r0) 2)).toReal = 1 - ratReal bp.r0 ^ 2 := by
      rw [qSubN_toReal QInt.one_valid hr02v, QInt.one_toReal, hr02r]
    have hk2r : (qMulN (qPow (rpToQ bp.r0) 2) (qSubN QInt.one (qPow (rpToQ bp.r0) 2))).toReal =
        ratReal bp.r0 ^ 2 * (1 - ratReal bp.r0 ^ 2) := by rw [qMulN_toReal hr02v hom2v, hr02r, hom2r]
    have hhsr : (qMulN (qSubN QInt.one (qPow (rpToQ bp.r0) 2))
        (qSubN QInt.one (qMulN (QInt.ofInt 3) (qPow (rpToQ bp.r0) 2)))).toReal =
        (1 - ratReal bp.r0 ^ 2) * (1 - 3 * ratReal bp.r0 ^ 2) := by
      rw [qMulN_toReal hom2v (qSubN_valid QInt.one_valid (qMulN_valid (QInt.ofInt_valid _) hr02v)),
          hom2r, qSubN_toReal QInt.one_valid (qMulN_valid (QInt.ofInt_valid _) hr02v), QInt.one_toReal,
          qMulN_toReal (QInt.ofInt_valid _) hr02v, QInt.ofInt_toReal, hr02r]; push_cast; ring
    refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, 0, Bmem_zero, fun a b y => ?_⟩
    unfold evalNonConst evalBiQ evalUniQ evalRhcAcc
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, QInt.zero_toReal, qNeg_toReal,
      qMulN_toReal hinv3v (qAddN_valid (qMulN_valid (QInt.ofInt_valid _) (qMulN_valid hk2v (qMulN_valid hvmv hdv)))
        (qMulN_valid (QInt.ofInt_valid _) (qMulN_valid hk2v (qMulN_valid hbLov hvmv)))),
      qAddN_toReal (qMulN_valid (QInt.ofInt_valid _) (qMulN_valid hk2v (qMulN_valid hvmv hdv)))
        (qMulN_valid (QInt.ofInt_valid _) (qMulN_valid hk2v (qMulN_valid hbLov hvmv))),
      qMulN_toReal (QInt.ofInt_valid _) (qMulN_valid hk2v (qMulN_valid hvmv hdv)),
      qMulN_toReal hk2v (qMulN_valid hvmv hdv), qMulN_toReal hvmv hdv,
      qMulN_toReal (QInt.ofInt_valid _) (qMulN_valid hk2v (qMulN_valid hbLov hvmv)),
      qMulN_toReal hk2v (qMulN_valid hbLov hvmv), qMulN_toReal hbLov hvmv,
      qMulN_toReal hinv3v (qAddN_valid (qMulN_valid hr04v hdv) (qMulN_valid hbmv hhsv)),
      qAddN_toReal (qMulN_valid hr04v hdv) (qMulN_valid hbmv hhsv),
      qMulN_toReal hr04v hdv, qMulN_toReal hbmv hhsv,
      QInt.ofInt_toReal, hinv3r, hk2r, hr04r, hhsr, hbmr, hvmr, rpToQ_toReal, hdr]
    push_cast; ring
  have h53b := nat_beq_false' h53
  by_cases h54 : idx = 54
  · subst h54; simp only [h49, h49b, h50, h50b, h51, h51b, h52, h52b, h53, h53b, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true]
    obtain ⟨hs2v, hs2r⟩ := qSecSlope_valid_toReal hvLov hvHiv hvle 2
    refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, 0, Bmem_zero, fun a b y => ?_⟩
    unfold evalNonConst evalBiQ evalUniQ evalRhcAcc
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, QInt.zero_toReal,
      qSubN_toReal (qMulN_valid (QInt.ofInt_valid _) (qPow_valid hvmv 2))
        (qMulN_valid (QInt.ofInt_valid _) (qMulN_valid (qPow_valid hbHiv 2) hs2v)),
      qMulN_toReal (QInt.ofInt_valid _) (qPow_valid hvmv 2),
      qMulN_toReal (QInt.ofInt_valid _) (qMulN_valid (qPow_valid hbHiv 2) hs2v),
      qMulN_toReal (qPow_valid hbHiv 2) hs2v,
      qPow_toReal hvmv 2, qPow_toReal hbHiv 2, QInt.ofInt_toReal, hvmr, hs2r, rpToQ_toReal,
      Rows.dfactOdd]
    have h15 : Nat.doubleFactorial 5 = 15 := rfl
    simp only [QInt.toReal, h15]
    push_cast; ring
  have h54b := nat_beq_false' h54
  by_cases h57 : idx ≤ 57
  · simp only [h49, h49b, h50, h50b, h51, h51b, h52, h52b, h53, h53b, h54, h54b, h57,
      Nat.ble_eq.mpr h57, ↓reduceIte, Bool.false_eq_true]
    obtain ⟨hsv, hsr⟩ := qSecSlope_valid_toReal hvLov hvHiv hvle (idx - 51 - 1)
    have hch : chooseNat (idx - 51) 2 = (idx - 51).choose 2 := by
      have : 4 ≤ idx - 51 ∧ idx - 51 ≤ 6 := by omega
      obtain ⟨h4, h6⟩ := this; interval_cases (idx - 51) <;> rfl
    have hdf : (dfactOddNat (idx - 51) : ℝ) = Rows.dfactOdd (idx - 51) := by
      have : 4 ≤ idx - 51 ∧ idx - 51 ≤ 6 := by omega
      obtain ⟨h4, h6⟩ := this; interval_cases (idx - 51) <;> simp [dfactOddNat, Rows.dfactOdd]
    refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, 0, Bmem_zero, fun a b y => ?_⟩
    unfold evalNonConst evalBiQ evalUniQ evalRhcAcc
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, QInt.zero_toReal, Nat.sub_eq, Nat.mul_eq,
      qSubN_toReal (qMulN_valid (QInt.ofNat_valid _) (qPow_valid hvmv _))
        (qMulN_valid (QInt.ofNat_valid _) (qMulN_valid (qPow_valid hbHiv 2) hsv)),
      qMulN_toReal (QInt.ofNat_valid _) (qPow_valid hvmv _),
      qMulN_toReal (QInt.ofNat_valid _) (qMulN_valid (qPow_valid hbHiv 2) hsv),
      qMulN_toReal (qPow_valid hbHiv 2) hsv,
      qPow_toReal hvmv _, qPow_toReal hbHiv 2, QInt.ofNat_toReal, hvmr, hsr, rpToQ_toReal]
    simp only [QInt.toReal]
    rw [hch, hdf]; push_cast; ring
  have h57b := nat_ble_false' h57
  -- Rows 58..66: chaos
  simp only [h49, h49b, h50, h50b, h51, h51b, h52, h52b, h53, h53b, h54, h54b, h57, h57b, h66,
    Nat.ble_eq.mpr h66, ↓reduceIte, Bool.false_eq_true]
  obtain ⟨hz3v, hz5v, hz3r, hz5r⟩ := chaosZ3Z5Q_spec idx
  have hzB := Bmem_chaosZ3Z5 idx
  have hk3B := Bmem_mul (Bmem_powNat hr0B 5) (Bmem_sub Bmem_one hr0B)
  have hk5B := Bmem_mul (Bmem_powNat hr0B 7) (Bmem_sub Bmem_one (Bmem_powNat hr0B 3))
  have hi3B := (secPowB_sound hbp 3).2; have hi5B := (secPowB_sound hbp 5).2
  have heaB := Bmem_eaB hbp
  have hc0B := Bmem_add
    (Bmem_neg (Bmem_mul (Bmem_mul hk3B (Bmem_sq hzB.1))
      (Bmem_mul (Bmem_rw' (Bmem_ofRat 3 2) (by norm_num : ((3 : ℤ) : ℝ) / (2 : ℕ) = 3 / 2)) hi3B)))
    (Bmem_mul hk5B (Bmem_sub
      (Bmem_add (Bmem_mul (Bmem_ofInt 30) (Bmem_mul hzB.2 hi3B))
                (Bmem_mul (Bmem_scalePow2_two hzB.2) heaB))
      (Bmem_mul (Bmem_ofInt 120) (Bmem_mul (Bmem_sq hzB.2) hi5B))))
  refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, _, hc0B, fun a b y => ?_⟩
  have hr02v := qPow_valid hr0v 2; have hr03v := qMulN_valid hr02v hr0v
  have hk3v := qMulN_valid (qPow_valid hr0v 5) (qSubN_valid QInt.one_valid hr0v)
  have hk5v := qMulN_valid (qPow_valid hr0v 7) (qSubN_valid QInt.one_valid hr03v)
  have hz32v := qPow_valid hz3v 2; have hz52v := qPow_valid hz5v 2
  obtain ⟨hs3v, hs3r⟩ := qSecSlope_valid_toReal hvLov hvHiv hvle 3
  obtain ⟨hs5v, hs5r⟩ := qSecSlope_valid_toReal hvLov hvHiv hvle 5
  have h32v : (⟨3, 2⟩ : QInt).valid = true := rfl
  have h94v : (⟨9, 4⟩ : QInt).valid = true := rfl
  have h34v : (⟨3, 4⟩ : QInt).valid = true := rfl
  have h32r : (⟨3, 2⟩ : QInt).toReal = 3 / 2 := by simp [QInt.toReal]
  have h94r : (⟨9, 4⟩ : QInt).toReal = 9 / 4 := by simp [QInt.toReal]
  have h34r : (⟨3, 4⟩ : QInt).toReal = 3 / 4 := by simp [QInt.toReal]
  have hr02r : (qPow (rpToQ bp.r0) 2).toReal = ratReal bp.r0 ^ 2 := qPow_toReal hr0v 2
  have hr03r : (qMulN (qPow (rpToQ bp.r0) 2) (rpToQ bp.r0)).toReal = ratReal bp.r0 ^ 3 := by
    rw [qMulN_toReal hr02v hr0v, hr02r]; rfl
  have hk3r : (qMulN (qPow (rpToQ bp.r0) 5) (qSubN QInt.one (rpToQ bp.r0))).toReal =
      ratReal bp.r0 ^ 5 * (1 - ratReal bp.r0) := by
    rw [qMulN_toReal (qPow_valid hr0v 5) (qSubN_valid QInt.one_valid hr0v),
        qPow_toReal hr0v 5, qSubN_toReal QInt.one_valid hr0v, QInt.one_toReal, rpToQ_toReal]
  have hk5r : (qMulN (qPow (rpToQ bp.r0) 7) (qSubN QInt.one (qMulN (qPow (rpToQ bp.r0) 2) (rpToQ bp.r0)))).toReal =
      ratReal bp.r0 ^ 7 * (1 - ratReal bp.r0 ^ 3) := by
    rw [qMulN_toReal (qPow_valid hr0v 7) (qSubN_valid QInt.one_valid hr03v),
        qPow_toReal hr0v 7, qSubN_toReal QInt.one_valid hr03v, QInt.one_toReal, hr03r, rpToQ_toReal]
  have hz32r : (qPow (chaosZ3Z5Q idx).1 2).toReal = (chaosZ3Z5Real idx).1 ^ 2 := by rw [qPow_toReal hz3v 2, hz3r]
  have hz52r : (qPow (chaosZ3Z5Q idx).2 2).toReal = (chaosZ3Z5Real idx).2 ^ 2 := by rw [qPow_toReal hz5v 2, hz5r]
  unfold evalNonConst evalBiQ evalUniQ evalRhcAcc
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, QInt.zero_toReal, QInt.one_toReal,
    qNeg_toReal, qMulN_toReal hr02v hcv,
    qAddN_toReal (qSubN_valid (qNeg_valid (qMulN_valid hr02v (qSubN_valid QInt.one_valid hr0v)))
        (qMulN_valid (qMulN_valid hk3v hz32v) (qMulN_valid h32v hs3v)))
      (qMulN_valid hk5v (qSubN_valid (qMulN_valid (QInt.ofInt_valid _) (qMulN_valid hz5v hs3v))
        (qMulN_valid (QInt.ofInt_valid _) (qMulN_valid hz52v hs5v)))),
    qSubN_toReal (qNeg_valid (qMulN_valid hr02v (qSubN_valid QInt.one_valid hr0v)))
      (qMulN_valid (qMulN_valid hk3v hz32v) (qMulN_valid h32v hs3v)),
    qMulN_toReal hr02v (qSubN_valid QInt.one_valid hr0v), qSubN_toReal QInt.one_valid hr0v,
    qMulN_toReal (qMulN_valid hk3v hz32v) (qMulN_valid h32v hs3v),
    qMulN_toReal hk3v hz32v, qMulN_toReal h32v hs3v,
    qMulN_toReal hk5v (qSubN_valid (qMulN_valid (QInt.ofInt_valid _) (qMulN_valid hz5v hs3v))
      (qMulN_valid (QInt.ofInt_valid _) (qMulN_valid hz52v hs5v))),
    qSubN_toReal (qMulN_valid (QInt.ofInt_valid _) (qMulN_valid hz5v hs3v))
      (qMulN_valid (QInt.ofInt_valid _) (qMulN_valid hz52v hs5v)),
    qMulN_toReal (QInt.ofInt_valid _) (qMulN_valid hz5v hs3v), qMulN_toReal hz5v hs3v,
    qMulN_toReal (QInt.ofInt_valid _) (qMulN_valid hz52v hs5v), qMulN_toReal hz52v hs5v,
    qAddN_toReal (qNeg_valid (qMulN_valid hk3v (qMulN_valid (qMulN_valid (QInt.ofInt_valid _) hz3v) hcv)))
      (qMulN_valid hk5v (qMulN_valid (QInt.ofInt_valid _) (qMulN_valid hz5v (qMulN_valid hvmv hcv)))),
    qMulN_toReal hk3v (qMulN_valid (qMulN_valid (QInt.ofInt_valid _) hz3v) hcv),
    qMulN_toReal (qMulN_valid (QInt.ofInt_valid _) hz3v) hcv,
    qMulN_toReal (QInt.ofInt_valid _) hz3v,
    qMulN_toReal hk5v (qMulN_valid (QInt.ofInt_valid _) (qMulN_valid hz5v (qMulN_valid hvmv hcv))),
    qMulN_toReal (QInt.ofInt_valid _) (qMulN_valid hz5v (qMulN_valid hvmv hcv)),
    qMulN_toReal hz5v (qMulN_valid hvmv hcv), qMulN_toReal hvmv hcv,
    qSubN_toReal (qMulN_valid hk3v (qAddN_valid (qMulN_valid (QInt.ofInt_valid _) hz3v)
        (qMulN_valid hz32v (qMulN_valid h94v hvLov))))
      (qMulN_valid hk5v (qMulN_valid (QInt.ofInt_valid _) (qMulN_valid hz5v hvmv))),
    qMulN_toReal hk3v (qAddN_valid (qMulN_valid (QInt.ofInt_valid _) hz3v)
      (qMulN_valid hz32v (qMulN_valid h94v hvLov))),
    qAddN_toReal (qMulN_valid (QInt.ofInt_valid _) hz3v) (qMulN_valid hz32v (qMulN_valid h94v hvLov)),
    qMulN_toReal hz32v (qMulN_valid h94v hvLov), qMulN_toReal h94v hvLov,
    qMulN_toReal hk5v (qMulN_valid (QInt.ofInt_valid _) (qMulN_valid hz5v hvmv)),
    qMulN_toReal (QInt.ofInt_valid _) (qMulN_valid hz5v hvmv), qMulN_toReal hz5v hvmv,
    qMulN_toReal hk5v (qMulN_valid (QInt.ofInt_valid _) (qMulN_valid hz5v hcv)),
    qMulN_toReal (QInt.ofInt_valid _) (qMulN_valid hz5v hcv), qMulN_toReal hz5v hcv,
    qSubN_toReal (qNeg_valid (qMulN_valid (qMulN_valid hk3v hz32v) h34v))
      (qMulN_valid hk5v (qMulN_valid (QInt.ofInt_valid _) hz5v)),
    qMulN_toReal (qMulN_valid hk3v hz32v) h34v,
    qMulN_toReal hk5v (qMulN_valid (QInt.ofInt_valid _) hz5v), qMulN_toReal (QInt.ofInt_valid _) hz5v,
    QInt.ofInt_toReal, hr02r, hk3r, hk5r, hz3r, hz5r, hz32r, hz52r, hs3r, hs5r, hvmr,
    h32r, h94r, h34r, rpToQ_toReal, hcr]
  push_cast; ring

private lemma rowExactPoly_sound_76_96 {bp : BoxParams} {r β v : ℝ} {idx : ℕ} (st : SrcState)
    (hbp : bp.Sound r β v) (hallow : isRowAllowed bp idx = true)
    (h76 : 76 ≤ idx) (h96 : idx ≤ 96) :
    (rowExactPoly bp idx st).Sound
      (fun a b y => rowPolyReal bp idx (ratReal bp.r0) st.cReal st.dReal a b y) := by
  have hdB := st.Bmem_dB
  have hbSumB := Bmem_add hbp.bLoB_ok hbp.bHiB_ok
  have hwMin := Bmem_rowWMinB hbp
  have hbHi2 := Bmem_sq hbp.bHiB_ok
  have hc0 := Bmem_khintchineC0B hbHi2 hwMin
  have hne : ∀ m, m < 76 → ¬(idx = m) := fun m hm => by omega
  have hle : ∀ m, m < 76 → ¬(idx ≤ m) := fun m hm => by omega
  have hlt : ∀ m, m ≤ 76 → ¬(idx < m) := fun m hm => by omega
  have hneq : ∀ m, m < 76 → Nat.beq idx m = false := fun m hm => nat_beq_false' (by omega)
  have hble : ∀ m, m < 76 → Nat.ble idx m = false := fun m hm => nat_ble_false' (by omega)
  unfold rowExactPoly rowPolyReal
  simp only [hallow, bnot, hbsel_true]
  simp only [hne 0 (by omega), hneq 0 (by omega), hne 1 (by omega), hneq 1 (by omega),
    hne 2 (by omega), hneq 2 (by omega), hne 3 (by omega), hneq 3 (by omega),
    hne 4 (by omega), hneq 4 (by omega), hne 5 (by omega), hneq 5 (by omega),
    hne 6 (by omega), hneq 6 (by omega), hle 10 (by omega), hble 10 (by omega),
    hne 11 (by omega), hneq 11 (by omega), hne 12 (by omega), hneq 12 (by omega),
    hne 13 (by omega), hneq 13 (by omega), hne 14 (by omega), hneq 14 (by omega),
    hne 15 (by omega), hneq 15 (by omega), hne 16 (by omega), hneq 16 (by omega),
    hle 21 (by omega), hble 21 (by omega), hne 22 (by omega), hneq 22 (by omega),
    hne 23 (by omega), hneq 23 (by omega), hne 24 (by omega), hneq 24 (by omega),
    hne 25 (by omega), hneq 25 (by omega), hle 33 (by omega), hble 33 (by omega),
    hle 37 (by omega), hble 37 (by omega), hlt 40 (by omega), hle 49 (by omega), hble 49 (by omega),
    hne 50 (by omega), hneq 50 (by omega), hne 51 (by omega), hneq 51 (by omega),
    hne 52 (by omega), hneq 52 (by omega), hne 53 (by omega), hneq 53 (by omega),
    hne 54 (by omega), hneq 54 (by omega), hle 57 (by omega), hble 57 (by omega),
    hle 66 (by omega), hble 66 (by omega), hlt 76 (by omega), h96, Nat.ble_eq.mpr h96,
    ↓reduceIte, Bool.false_eq_true]
  have hts_spec : ∀ k : ℕ, (rpToQ (tsRat k)).valid = true ∧ (rpToQ (tsRat k)).toReal = tsReal k := fun k => by
    rcases k with _ | _ | _ | _ | _ | _ | _ <;> exact ⟨rfl, rfl⟩
  have hPair : ∀ (k : ℕ) (capB : B) (capR : ℝ), Bmem capB capR →
      DualPolyAcc.Sound
        { fTerms := [], aTerms := [], bTerms := []
          cTerms := [(2, qSubN (qMulN ⟨3, 2⟩ (rpToQ (tsRat k))) ⟨399, 500⟩)]
          c00B := B.mul (B.mul (B.sub (B.sub (B.mul (B.ofRat 3 2) (Base97Eval.qToB (tsRat k))) kappaB) capB)
                    (B.add bp.bLoB bp.bHiB)) st.dB }
        (fun _ _ y => ((3 / 2 : ℝ) * tsReal k - kappa) * y ^ 2 +
          (((3 / 2 : ℝ) * tsReal k - kappa) - capR) * (ratReal bp.bLo + ratReal bp.bHi) * st.dReal) := by
    intro k capB capR hcap
    obtain ⟨htsv, htsr⟩ := hts_spec k
    have h32v : (⟨3, 2⟩ : QInt).valid = true := rfl
    have hkv : (⟨399, 500⟩ : QInt).valid = true := rfl
    have h32r : (⟨3, 2⟩ : QInt).toReal = 3 / 2 := by simp [QInt.toReal]
    have hkr : (⟨399, 500⟩ : QInt).toReal = kappa := by simp [QInt.toReal, kappa]
    have haB : Bmem (B.sub (B.mul (B.ofRat 3 2) (Base97Eval.qToB (tsRat k))) kappaB)
        ((3 / 2 : ℝ) * tsReal k - kappa) :=
      Bmem_sub (Bmem_mul (Bmem_rw' (Bmem_ofRat 3 2) (by norm_num : ((3 : ℤ) : ℝ) / (2 : ℕ) = 3 / 2))
        (Bmem_tsB k)) Bmem_kappaB
    refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid,
      _, Bmem_mul (Bmem_mul (Bmem_sub haB hcap) hbSumB) hdB, fun a b y => ?_⟩
    unfold evalNonConst evalBiQ evalUniQ evalRhcAcc
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, QInt.zero_toReal,
      qSubN_toReal (qMulN_valid h32v htsv) hkv, qMulN_toReal h32v htsv, h32r, htsr, hkr]
    ring
  by_cases h82 : idx ≤ 82
  · simp only [h82, Nat.ble_eq.mpr h82, ↓reduceIte]; exact hPair _ _ _ hc0
  have h82b := nat_ble_false' h82
  by_cases h89 : idx ≤ 89
  · simp only [h82, h82b, h89, Nat.ble_eq.mpr h89, ↓reduceIte, Bool.false_eq_true]
    exact hPair _ _ _ (Bmem_khintchineRefCapB hc0)
  have h89b := nat_ble_false' h89
  simp only [h82, h82b, h89, h89b, ↓reduceIte, Bool.false_eq_true]
  exact hPair _ _ _ (Bmem_khintchineSteinCapB hbHi2 hwMin hc0)

private lemma rowExactPoly_sound_99_114 {bp : BoxParams} {r β v : ℝ} {idx : ℕ} (st : SrcState)
    (hbp : bp.Sound r β v) (hallow : isRowAllowed bp idx = true)
    (h99 : 99 ≤ idx) (h114 : idx ≤ 114) :
    (rowExactPoly bp idx st).Sound
      (fun a b y => rowPolyReal bp idx (ratReal bp.r0) st.cReal st.dReal a b y) := by
  obtain ⟨_, _, hr0v, _, _, _, _, _⟩ := boxParams_qValid hbp
  have hdB := st.Bmem_dB
  have hne : ∀ m, m < 99 → ¬(idx = m) := fun m hm => by omega
  have hle : ∀ m, m < 99 → ¬(idx ≤ m) := fun m hm => by omega
  have hlt : ∀ m, m ≤ 99 → ¬(idx < m) := fun m hm => by omega
  have hneq : ∀ m, m < 99 → Nat.beq idx m = false := fun m hm => nat_beq_false' (by omega)
  have hble : ∀ m, m < 99 → Nat.ble idx m = false := fun m hm => nat_ble_false' (by omega)
  unfold rowExactPoly rowPolyReal
  simp only [hallow, bnot, hbsel_true]
  simp only [hne 0 (by omega), hneq 0 (by omega), hne 1 (by omega), hneq 1 (by omega),
    hne 2 (by omega), hneq 2 (by omega), hne 3 (by omega), hneq 3 (by omega),
    hne 4 (by omega), hneq 4 (by omega), hne 5 (by omega), hneq 5 (by omega),
    hne 6 (by omega), hneq 6 (by omega), hle 10 (by omega), hble 10 (by omega),
    hne 11 (by omega), hneq 11 (by omega), hne 12 (by omega), hneq 12 (by omega),
    hne 13 (by omega), hneq 13 (by omega), hne 14 (by omega), hneq 14 (by omega),
    hne 15 (by omega), hneq 15 (by omega), hne 16 (by omega), hneq 16 (by omega),
    hle 21 (by omega), hble 21 (by omega), hne 22 (by omega), hneq 22 (by omega),
    hne 23 (by omega), hneq 23 (by omega), hne 24 (by omega), hneq 24 (by omega),
    hne 25 (by omega), hneq 25 (by omega), hle 33 (by omega), hble 33 (by omega),
    hle 37 (by omega), hble 37 (by omega), hlt 40 (by omega), hle 49 (by omega), hble 49 (by omega),
    hne 50 (by omega), hneq 50 (by omega), hne 51 (by omega), hneq 51 (by omega),
    hne 52 (by omega), hneq 52 (by omega), hne 53 (by omega), hneq 53 (by omega),
    hne 54 (by omega), hneq 54 (by omega), hle 57 (by omega), hble 57 (by omega),
    hle 66 (by omega), hble 66 (by omega), hlt 76 (by omega), hle 96 (by omega), hble 96 (by omega),
    hlt 99 (by omega), ↓reduceIte, Bool.false_eq_true]
  by_cases h102 : idx ≤ 102
  · simp only [h102, Nat.ble_eq.mpr h102, ↓reduceIte]
    have he := Bmem_rhcExpB hbp
    interval_cases idx
    · simp only [Nat.beq_refl, ↓reduceIte]
      have hm := (secLinB_sound hbp
        (Bmem_neg (Bmem_rpow01Ball (Bmem_scalePow2_half (Bmem_sub Bmem_one hbp.bLoB_ok)) he))
        (Bmem_neg (Bmem_rpow01Ball (Bmem_scalePow2_half (Bmem_sub Bmem_one hbp.bHiB_ok)) he))).1
      refine ⟨QInt.one_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, _, Bmem_neg (Bmem_mul hm hdB),
        fun a b y => ?_⟩
      have h1 : (1 - b + a) / 2 = (1 + a - b) / 2 := by ring
      have h2 : (1 - b - a) / 2 = (1 - a - b) / 2 := by ring
      simp [evalNonConst, evalBiQ, evalUniQ, evalRhcAcc, h1, h2]; ring
    · simp only [Nat.reduceEqDiff, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true, show Nat.beq 100 99 = false by rfl]
      have hm := (secLinB_sound hbp (Bmem_neg (Bmem_rpow01Ball hbp.bLoB_ok he))
        (Bmem_neg (Bmem_rpow01Ball hbp.bHiB_ok he))).1
      refine ⟨QInt.zero_valid, QInt.one_valid, QInt.zero_valid, QInt.zero_valid, _, Bmem_neg (Bmem_mul hm hdB),
        fun a b y => ?_⟩
      simp [evalNonConst, evalBiQ, evalUniQ, evalRhcAcc]; ring
    · simp only [Nat.reduceEqDiff, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true,
        show Nat.beq 101 99 = false by rfl, show Nat.beq 101 100 = false by rfl]
      have hm := (secLinB_sound hbp (Bmem_neg (Bmem_rpow01Ball (Bmem_sub Bmem_one hbp.bLoB_ok) he))
        (Bmem_neg (Bmem_rpow01Ball (Bmem_sub Bmem_one hbp.bHiB_ok) he))).1
      refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.one_valid, QInt.zero_valid, _, Bmem_neg (Bmem_mul hm hdB),
        fun a b y => ?_⟩
      simp [evalNonConst, evalBiQ, evalUniQ, evalRhcAcc]; ring
    · simp only [Nat.reduceEqDiff, ↓reduceIte, Bool.false_eq_true,
        show Nat.beq 102 99 = false by rfl, show Nat.beq 102 100 = false by rfl, show Nat.beq 102 101 = false by rfl]
      have hm := (secLinB_sound hbp
        (Bmem_neg (Bmem_rpow01Ball (Bmem_scalePow2_half (Bmem_add Bmem_one hbp.bLoB_ok)) he))
        (Bmem_neg (Bmem_rpow01Ball (Bmem_scalePow2_half (Bmem_add Bmem_one hbp.bHiB_ok)) he))).1
      refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.one_valid, _, Bmem_neg (Bmem_mul hm hdB),
        fun a b y => ?_⟩
      have h1 : (1 + b + a) / 2 = (1 + a + b) / 2 := by ring
      have h2 : (1 + b - a) / 2 = (1 - a + b) / 2 := by ring
      simp [evalNonConst, evalBiQ, evalUniQ, evalRhcAcc, h1, h2]; ring
  have h102b := nat_ble_false' h102
  by_cases h106 : idx ≤ 106
  · simp only [h102, h102b, h106, Nat.ble_eq.mpr h106, ↓reduceIte, Bool.false_eq_true]
    have hk_cases : hcCompK (idx - 103) = 2 ∨ hcCompK (idx - 103) = 3 ∨
        hcCompK (idx - 103) = 4 ∨ hcCompK (idx - 103) = 6 := by
      have : idx - 103 ≤ 3 := by omega
      interval_cases (idx - 103) <;> simp [hcCompK]
    have hk1 : 1 ≤ hcCompK (idx - 103) := by rcases hk_cases with h | h | h | h <;> omega
    have he := Bmem_hcExpB hbp hk1
    have hm := (secLinB_sound hbp (Bmem_rpow01Ball (Bmem_sub Bmem_one hbp.bLoB_ok) he)
      (Bmem_rpow01Ball (Bmem_sub Bmem_one hbp.bHiB_ok) he)).1
    refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid,
      _, Bmem_sub Bmem_one (Bmem_mul hm hdB), fun a b y => ?_⟩
    unfold evalNonConst evalUniQ evalRhcAcc
    simp only [List.map_nil, List.sum_nil, mul_zero, add_zero, zero_mul, sub_zero, QInt.zero_toReal, Nat.sub_eq]
    have hbi := evalBiQ_binomOnePlusQ_sub (hcCompK (idx - 103)) hk_cases a b
    linarith
  have h106b := nat_ble_false' h106
  by_cases h110 : idx ≤ 110
  · simp only [h102, h102b, h106, h106b, h110, Nat.ble_eq.mpr h110, ↓reduceIte, Bool.false_eq_true]
    have hk_cases : hcCompK (idx - 107) = 2 ∨ hcCompK (idx - 107) = 3 ∨
        hcCompK (idx - 107) = 4 ∨ hcCompK (idx - 107) = 6 := by
      have : idx - 107 ≤ 3 := by omega
      interval_cases (idx - 107) <;> simp [hcCompK]
    have hk1 : 1 ≤ hcCompK (idx - 107) := by rcases hk_cases with h | h | h | h <;> omega
    have he := Bmem_hcExpB hbp hk1
    have hm := (secLinB_sound hbp
      (Bmem_rpow01Ball (Bmem_scalePow2_half (Bmem_add Bmem_one hbp.bLoB_ok)) he)
      (Bmem_rpow01Ball (Bmem_scalePow2_half (Bmem_add Bmem_one hbp.bHiB_ok)) he)).1
    refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid,
      _, Bmem_sub (Bmem_ofRat 1 (Nat.pow 2 (hcCompK (idx - 107)))) (Bmem_mul hm hdB), fun a b y => ?_⟩
    unfold evalNonConst evalUniQ evalRhcAcc
    simp only [List.map_nil, List.sum_nil, mul_zero, add_zero, zero_mul, sub_zero, QInt.zero_toReal,
      Nat.sub_eq, Nat.pow_eq]
    have hbi := evalBiQ_hcUVPolyQ_v (hcCompK (idx - 107)) hk_cases a b
    push_cast at hbi ⊢; linarith
  have h110b := nat_ble_false' h110
  simp only [h102, h102b, h106, h106b, h110, h110b, h114, ↓reduceIte, Bool.false_eq_true]
  have hk_cases : hcFullK (idx - 111) = 3 ∨ hcFullK (idx - 111) = 4 ∨
      hcFullK (idx - 111) = 6 ∨ hcFullK (idx - 111) = 8 := by
    have : idx - 111 ≤ 3 := by omega
    interval_cases (idx - 111) <;> simp [hcFullK]
  refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid,
    _, Bmem_ofRat 1 (Nat.pow 2 (hcFullK (idx - 111))), fun a b y => ?_⟩
  unfold evalNonConst evalUniQ evalRhcAcc
  simp only [List.map_nil, List.sum_nil, mul_zero, add_zero, zero_mul, sub_zero, QInt.zero_toReal,
    Nat.sub_eq, Nat.pow_eq]
  have hbi := evalBiQ_hcFPolyQ (hcFullK (idx - 111)) hk_cases hr0v a b
  simpa [rpToQ_toReal] using hbi.symm

/-- **Master Exact Polynomial Soundness for All 102 Active Base97 / HC / RHC Rows (`0..114`)**. -/
theorem rowExactPoly_sound {bp : BoxParams} {r β v : ℝ} {idx : ℕ} (st : SrcState)
    (hbp : bp.Sound r β v) (hallow : isRowAllowed bp idx = true) :
    (rowExactPoly bp idx st).Sound
      (fun a b y => rowPolyReal bp idx (ratReal bp.r0) st.cReal st.dReal a b y) := by
  obtain ⟨hle114, _, _, _⟩ := Base97Sound.isRowAllowed_spec hallow
  by_cases h16 : idx ≤ 16
  · exact rowExactPoly_sound_0_16 st hbp hallow h16
  by_cases h37 : idx ≤ 37
  · exact rowExactPoly_sound_17_37 st hbp hallow (by omega) h37
  by_cases h66 : idx ≤ 66
  · have h40 : 40 ≤ idx := by
      have := (Base97Sound.isRowAllowed_spec hallow).2.1; omega
    exact rowExactPoly_sound_40_66 st hbp hallow h40 h66
  by_cases h96 : idx ≤ 96
  · have h76 : 76 ≤ idx := by
      have := (Base97Sound.isRowAllowed_spec hallow).2.1; omega
    exact rowExactPoly_sound_76_96 st hbp hallow h76 h96
  · have h99 : 99 ≤ idx := by
      have := (Base97Sound.isRowAllowed_spec hallow).2.1; omega
    exact rowExactPoly_sound_99_114 st hbp hallow h99 hle114

end YuQ9.Cert.LeafPolyBridge


