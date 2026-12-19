-- Prove2me | Definitions.hex_e5.hex_e4.Def_QStab_Stage2_Cont_Theorem
-- name    : QStab_Stage2_Cont_Theorem
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T16:37:40.852488+00:00
-- url     : https://prove2.me/theorems/e5e41e96-54d6-52ea-86df-a19fd9a7e1d0
-- title:
--   QStab.Stage2.Cont.Theorem: verbatim lift of upstream QStab/Stage2/Cont/Theorem.lean
-- statement:
--   Verbatim lift of upstream browse/QStab/Stage2/Cont/Theorem.lean into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and the body is otherwise byte-identical to upstream: 7 public constants. The whole transitive import closure was checked for duplicate public constants, populated namespaces and name coverage before submission. Part of the YuQ9 downstream lane.

import Definitions.hex_45.hex_d1.Def_OAIQ852BL002
import Definitions.hex_e4.hex_5f.Def_QStab_Stage2_Cont_Central
import Definitions.hex_2a.hex_bf.Def_QStab_Stage2_Cont_CertIface
import Definitions.hex_c5.hex_fa.Def_QStab_Stage2_Cont_Flow
import Definitions.hex_f5.hex_32.Def_YuHalf_Cert_ContStart
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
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
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.GCD
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Factorial.Basic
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
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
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
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.CountableInter
import Mathlib.Order.Filter.Curry
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Ultrafilter.Basic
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
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Invariant.Galois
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
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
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
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.WithTop

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Section 10.6 and (C) Theorem `flow`: assembly of the extended continuation

Proves `(C)` Theorem `flow` (`refs/check/corrections_and_improvements.tex`, l. 566–592;
`(M)` Theorem 10.1 and Section 10.6, `refs/M/qstability_below_one_v6.txt`, l. 3218–3228, 3799–3820)
with **zero `sorry`s** in this file, assembling:
* `sec9_at_27_50` (`Start.lean`): inequality and strictness at `ρ_0 = 27/50` from Section 9;
* `crossing_lemma` and `eq_case_energy_le` (`Flow.lean`): `(M)` Lemma 10.7 and Section 10.6;
* `scalarHyp_of_mem` (`CertIface.lean`): `(C)` Lemma `continuationcert` on `[1/4, 27/50]`;
* `prop_10_10` (`Central.lean`): `(M)` Proposition 10.10.
-/

namespace QStab.Cont

open Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Symmetry and dictator helpers -/

/-- Input-reversal symmetry `E D(T_ρ f) = E D(T_{|ρ|} f)` (`(M)` l. 3800; `(C)` l. 590). -/
theorem E_D_T_abs_cont (f : (ι → Bool) → ℝ) (ρ : ℝ) :
    E (fun x => Spec.D (T ρ f x)) = E (fun x => Spec.D (T |ρ| f x)) := by
  rcases le_or_gt 0 ρ with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h]
    have hT : ∀ x, T ρ f x = T (-ρ) f (fun i => !x i) := by
      intro x
      have := T_neg (-ρ) f x
      rwa [neg_neg] at this
    simp_rw [hT]
    exact E_comp_not (fun y => Spec.D (T (-ρ) f y))

/-- Dictators attain `E D(T_ρ f) = D(ρ)` (`(M)` l. 3454, 3808). -/
theorem dictator_eq_cont {f : (ι → Bool) → ℝ} (hf : IsDictator f) (ρ : ℝ) :
    E (fun x => Spec.D (T ρ f x)) = Spec.D ρ := by
  have key : ∀ x, Spec.D (T ρ f x) = Spec.D ρ := by
    intro x
    obtain ⟨i, hi | hi⟩ := hf
    · have hfe : f = fun y => sgn (y i) := funext hi
      rw [hfe, T_sgn]
      unfold sgn
      split_ifs <;> simp [D_neg]
    · have hfe : f = fun y => (-1) * sgn (y i) := funext fun y => by rw [hi]; ring
      rw [hfe, T_smul, T_sgn]
      unfold sgn
      split_ifs <;> simp [D_neg]
  simp_rw [key]
  exact E_const _

/-! ## Positive-correlation continuation (`ρ ∈ [1/4, 27/50]`) -/

/-- `(C)` Theorem `flow` inequality for `ρ ∈ [1/4, 27/50]` (`(M)` Section 10.6 Inequality, l. 3803–3807;
`(C)` l. 587–588): for balanced Boolean `f`, `D(ρ) ≤ E D(T_ρ f)`. -/
theorem flow_pos_ineq {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρ : ℝ} (hρ : ρ ∈ Icc (1 / 4 : ℝ) (27 / 50)) :
    Spec.D ρ ≤ E (fun x => Spec.D (T ρ f x)) := by
  rcases hρ.2.eq_or_lt with rfl | hlt
  · exact (sec9_at_27_50 hB hbal).1
  · by_contra! hneg
    obtain ⟨r, hr_mem, hr_D, hr_E⟩ :=
      crossing_lemma hB hbal (by linarith [hρ.1]) hlt (by norm_num) (sec9_at_27_50 hB hbal).1 hneg
    have hr_cc : r ∈ Icc (1 / 4 : ℝ) (27 / 50) := ⟨by linarith [hρ.1, hr_mem.1], hr_mem.2⟩
    have hr_oo : r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr_cc.1], by linarith [hr_cc.2]⟩
    have hd : IsDictator f := prop_10_10 hB hbal hr_oo (scalarHyp_of_mem hr_cc) hr_D hr_E
    have heq := dictator_eq_cont hd ρ
    linarith

/-- `(C)` Theorem `flow` equality case for `ρ ∈ [1/4, 27/50]` (`(M)` Section 10.6 Equality, l. 3808–3818;
`(C)` l. 589–590): if `E D(T_ρ f) = D(ρ)` for balanced Boolean `f`, then `f` is a dictator. -/
theorem flow_pos_eq {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρ : ℝ} (hρ : ρ ∈ Icc (1 / 4 : ℝ) (27 / 50))
    (heq : E (fun x => Spec.D (T ρ f x)) = Spec.D ρ) :
    IsDictator f := by
  rcases hρ.2.eq_or_lt with rfl | hlt
  · exact (sec9_at_27_50 hB hbal).2 heq
  · have hE : energy (T ρ f) ≤ K ρ :=
      eq_case_energy_le hB hbal (by norm_num) (by norm_num) ⟨hρ.1, hlt⟩
        (fun r hr => flow_pos_ineq hB hbal hr) heq
    have hρ_oo : ρ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
    exact prop_10_10 hB hbal hρ_oo (scalarHyp_of_mem hρ) heq hE

/-! ## Two-sided extended continuation (`1/4 ≤ |ρ| ≤ 27/50`, `(C)` Theorem `flow`, l. 566–592) -/

/-- `(C)` Theorem `flow` (inequality, l. 566–570): for balanced Boolean `f` and `1/4 ≤ |ρ| ≤ 27/50`,
`D(|ρ|) ≤ E D(T_ρ f)`. -/
theorem flow_ineq {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρ : ℝ} (hρ1 : 1 / 4 ≤ |ρ|) (hρ2 : |ρ| ≤ 27 / 50) :
    Spec.D |ρ| ≤ E (fun x => Spec.D (T ρ f x)) := by
  rw [E_D_T_abs_cont]
  exact flow_pos_ineq hB hbal ⟨hρ1, hρ2⟩

/-- `(C)` Theorem `flow` (equality only for dictators, l. 566–571): for balanced Boolean `f` and
`1/4 ≤ |ρ| ≤ 27/50`, `E D(T_ρ f) = D(|ρ|)` implies `IsDictator f`. -/
theorem flow_eq {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρ : ℝ} (hρ1 : 1 / 4 ≤ |ρ|) (hρ2 : |ρ| ≤ 27 / 50)
    (heq : E (fun x => Spec.D (T ρ f x)) = Spec.D |ρ|) :
    IsDictator f := by
  rw [E_D_T_abs_cont] at heq
  exact flow_pos_eq hB hbal ⟨hρ1, hρ2⟩ heq

/-- `(C)` Theorem `flow` (combined statement with `D(ρ)` and `iff`, l. 566–571):
for balanced Boolean `f` and `1/4 ≤ |ρ| ≤ 27/50`, `D(ρ) ≤ E D(T_ρ f)` and
`E D(T_ρ f) = D(ρ) ↔ IsDictator f`. -/
theorem flow_main {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρ : ℝ} (hρ1 : 1 / 4 ≤ |ρ|) (hρ2 : |ρ| ≤ 27 / 50) :
    Spec.D ρ ≤ E (fun x => Spec.D (T ρ f x)) ∧
      (E (fun x => Spec.D (T ρ f x)) = Spec.D ρ ↔ IsDictator f) := by
  refine ⟨?_, ⟨fun heq => ?_, fun hd => dictator_eq_cont hd ρ⟩⟩
  · rw [← D_abs]
    exact flow_ineq hB hbal hρ1 hρ2
  · rw [← D_abs] at heq
    exact flow_eq hB hbal hρ1 hρ2 heq

end QStab.Cont


