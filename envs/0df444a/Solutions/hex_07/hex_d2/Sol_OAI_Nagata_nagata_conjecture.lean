-- Prove2me | solution 1 for OAI.Nagata.nagata_conjecture
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T09:56:56.192011+00:00
-- url     : https://prove2.me/submissions/5e254caa-e4d2-41bb-a0e9-feaae962fd7d

import Lean
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Action.Units
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Irreducible.Defs
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Monomial
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Analytic.CPolynomial
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.Interval.Finset.Fin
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
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.IsPrincipal
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.Ideal
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Constructions
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Topology.Order
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Definitions.hex_e1.hex_88.Def_Nagata
import Definitions.hex_4c.hex_9a.Def_NagataCurves
import Definitions.hex_0e.hex_6c.Def_OAIQ540NAGB000
import Theorems.hex_20.hex_92.Thm_OAI_Nagata_nagata_conjecture_coordinates

section
-- module Solutions.OAIQ540NAG.PlaneCurves_AffineMultiplicity
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Affine maximal ideals, local rings, and multiplicity predicates
-/

section

/-!
# Affine polynomial multiplicity lower bounds
-/

namespace Nagata.AffineMultiplicity

variable {σ K : Type*} [CommRing K]

/-- An isomorphism of polynomial coordinate rings carrying evaluation at `q`
to evaluation at `p` carries the actual point ideal to the actual point ideal. -/
theorem pointIdeal_map_of_eval_compatible {τ : Type*}
    (p : σ → K) (q : τ → K)
    (e : MvPolynomial σ K ≃+* MvPolynomial τ K)
    (h : ∀ f, MvPolynomial.eval q (e f) = MvPolynomial.eval p f) :
    Ideal.map e (pointIdeal p) = pointIdeal q := by
  ext g
  rw [Ideal.mem_map_of_equiv]
  constructor
  · rintro ⟨f, hf, rfl⟩
    rw [pointIdeal_mem_iff, h]
    exact (pointIdeal_mem_iff p f).mp hf
  · intro hg
    refine ⟨e.symm g, ?_, e.apply_symm_apply g⟩
    rw [pointIdeal_mem_iff, ← h, e.apply_symm_apply]
    exact (pointIdeal_mem_iff q g).mp hg

/-- Algebraic coordinate-ring isomorphisms preserve ideal-power multiplicity.
The compatibility hypothesis concerns evaluation, not any order bound. -/
theorem orderAtLeast_equiv_iff {τ : Type*}
    (p : σ → K) (q : τ → K)
    (e : MvPolynomial σ K ≃+* MvPolynomial τ K)
    (h : ∀ f, MvPolynomial.eval q (e f) = MvPolynomial.eval p f)
    (m : ℕ) (f : MvPolynomial σ K) :
    orderAtLeast q m (e f) ↔ orderAtLeast p m f := by
  unfold orderAtLeast
  rw [← pointIdeal_map_of_eval_compatible p q e h, ← Ideal.map_pow]
  exact Ideal.apply_mem_of_equiv_iff

end Nagata.AffineMultiplicity

end

section

/-!
# Affine polynomial order and the actual local ring

The crucial contraction statement uses primary powers of a maximal ideal.
It is false for arbitrary powers of a prime ideal. All required maximality
hypotheses are proved for the evaluation ideals used here.
-/

namespace Nagata.AffineMultiplicity

section MaximalIdeal

variable {R : Type*} [CommRing R] (I : Ideal R) (hI : I.IsMaximal)

include hI

theorem maximalIdeal_power_radical {m : ℕ} (hm : m ≠ 0) :
    (I ^ m).radical = I := by
  rw [Ideal.radical_pow I hm, hI.isPrime.radical]

theorem maximalIdeal_power_isPrimary {m : ℕ} (hm : m ≠ 0) :
    (I ^ m).IsPrimary := by
  apply Ideal.isPrimary_of_isMaximal_radical
  rwa [maximalIdeal_power_radical I hI hm]

/-- Elements outside a maximal ideal cancel from membership in every power. -/
theorem maximalIdeal_power_mul_iff (m : ℕ) (f g : R) (hg : g ∉ I) :
    g * f ∈ I ^ m ↔ f ∈ I ^ m := by
  by_cases hm : m = 0
  · simp [hm]
  constructor
  · intro h
    have hfg : f * g ∈ I ^ m := by simpa only [mul_comm] using h
    rcases (Ideal.isPrimary_iff.mp (maximalIdeal_power_isPrimary I hI hm)).2 hfg
      with hf | hg'
    · exact hf
    · rw [maximalIdeal_power_radical I hI hm] at hg'
      exact (hg hg').elim
  · exact (I ^ m).mul_mem_left g

theorem maximalIdeal_power_comap_map
    [I.IsPrime] (S : Type*) [CommRing S] [Algebra R S]
    [IsLocalization.AtPrime S I] (m : ℕ) :
    Ideal.comap (algebraMap R S) (Ideal.map (algebraMap R S) (I ^ m)) = I ^ m := by
  by_cases hm : m = 0
  · simp [hm, Ideal.map_top]
  apply IsLocalization.under_map_of_isPrimary_disjoint I.primeCompl S
    (maximalIdeal_power_isPrimary I hI hm)
  apply Set.disjoint_left.mpr
  intro x hx hxm
  exact hx (Ideal.pow_le_self hm hxm)

/-- Affine maximal-ideal power membership equals membership after passing to
the actual local ring at that ideal. -/
theorem maximalIdeal_power_localization_iff
    [I.IsPrime] (S : Type*) [CommRing S] [Algebra R S]
    [IsLocalization.AtPrime S I] [IsLocalRing S] (m : ℕ) (f : R) :
    algebraMap R S f ∈ IsLocalRing.maximalIdeal S ^ m ↔ f ∈ I ^ m := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal I S, ← Ideal.map_pow]
  change f ∈ Ideal.comap (algebraMap R S) (Ideal.map (algebraMap R S) (I ^ m)) ↔ _
  rw [maximalIdeal_power_comap_map I hI S m]

end MaximalIdeal

section AffinePoint

variable {σ F : Type*} [Field F]

/-- Cancellation by an affine polynomial nonvanishing at the point. This
applies in particular to the denominators on projective chart overlaps. -/
theorem orderAtLeast_nonvanishing_mul_iff (p : σ → F) (m : ℕ)
    (f g : MvPolynomial σ F) (hg : MvPolynomial.eval p g ≠ 0) :
    orderAtLeast p m (g * f) ↔ orderAtLeast p m f := by
  apply maximalIdeal_power_mul_iff (pointIdeal p) (pointIdeal_isMaximal p)
  intro h
  exact hg ((pointIdeal_mem_iff p g).mp h)

/-- The affine ideal-power definition is faithfully identified with local
maximal-ideal power membership; no extra geometric assumption is used. -/
theorem localOrderAtLeast_iff (p : σ → F) (m : ℕ) (f : MvPolynomial σ F) :
    localOrderAtLeast p m f ↔ orderAtLeast p m f :=
  maximalIdeal_power_localization_iff (pointIdeal p) (pointIdeal_isMaximal p)
    (PointLocalRing p) m f

end AffinePoint

end Nagata.AffineMultiplicity

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_Configuration
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Ordered distinct plane configurations and product Zariski geometry
-/

section

/-!
# Concrete projective configuration geometry

Source: manuscript §1, definition of `U_r` and the incidence loci.

Projective points are actual one-dimensional complex subspaces, represented by
the library's quotient of nonzero vectors. The product Zariski closed subsets
are defined by simultaneous multihomogeneous equations in all point coordinates.
This is not the topological product of the individual Zariski topologies.
-/

noncomputable section

namespace Nagata.ProjectiveGeometry

open scoped BigOperators

theorem dehomogenize_mul (c : Fin 3) (F G : MvPolynomial (Fin 3) ℂ) :
    dehomogenize c (F * G) = dehomogenize c F * dehomogenize c G := by
  exact MvPolynomial.eval₂_mul _ _

theorem dehomogenize_C (c : Fin 3) (a : ℂ) :
    dehomogenize c (MvPolynomial.C a) = MvPolynomial.C a :=
  MvPolynomial.eval₂_C _ _ a

end Nagata.ProjectiveGeometry

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_Forms
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Homogeneous polynomial forms and dehomogenization
-/

section

/-!
# Nonzero homogeneous plane forms and products

The polynomial part of the permutation-product and common-multiple
constructions in manuscript §1, Lemma `lem:universal`.
-/

noncomputable section

namespace Nagata.W16

/-- Homogeneous scaling after an arbitrary coefficient-ring map. This version
also applies to evaluations in localizations of affine coordinate rings. -/
theorem homogeneous_eval₂_scale {σ K R : Type*} [CommSemiring K] [CommSemiring R]
    {F : MvPolynomial σ K} {d : ℕ} (hF : F.IsHomogeneous d)
    (k : K →+* R) (x : σ → R) (a : R) :
    MvPolynomial.eval₂ k (fun i => a * x i) F =
      a ^ d * MvPolynomial.eval₂ k x F := by
  classical
  simp only [MvPolynomial.eval₂_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hF.degree_eq_sum_deg_support hu]
  ac_rfl

open scoped BigOperators

end Nagata.W16

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_ChartMultiplicityBridge
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
attribute [-simp] _root_.OAI.Nagata.W06.TorusConfiguration.embeddedConfiguration_apply _root_.OAI.Nagata.W06.TorusConfiguration.reindexConfiguration_apply _root_.OAI.Nagata.W16.AssociatedBundle.base_mk _root_.OAI.Nagata.W16.AssociatedBundle.base_vectorOfBase _root_.OAI.Nagata.W16.AssociatedBundle.fiberCoordinate_vectorOfBase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Equivalence of projective and affine ideal-power multiplicity
-/

section

/-!
# Concrete chart evaluation and local-ring bridges
-/

noncomputable section

namespace Nagata.ProjectiveGeometry

theorem localChartDenominatorUnit_val (b c : Fin 3) (p : PlanePoint)
    (hb : p.rep b ≠ 0) (hc : p.rep c ≠ 0) :
    (localChartDenominatorUnit b c p hb hc : ChartLocalRing b p) =
      localHomogeneousCoordinates b p c :=
  (localHomogeneousCoordinates_isUnit b c p hb hc).unit_spec

theorem eval₂_dehomogenize {R : Type*} [CommSemiring R]
    (k : ℂ →+* R) (x : Fin 3 → R) (c : Fin 3) (hc : x c = 1)
    (F : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial.eval₂ k (fun j : ChartVariables c => x j.val) (dehomogenize c F) =
      MvPolynomial.eval₂ k x F := by
  rw [dehomogenize, ← MvPolynomial.eval₂_assoc]
  congr 1
  funext j
  by_cases hj : j = c
  · subst j
    simp [hc]
  · simp [hj]

theorem eval₂_localHomogeneousCoordinates (b : Fin 3) (p : PlanePoint)
    (F : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial.eval₂
      ((algebraMap (MvPolynomial (ChartVariables b) ℂ) (ChartLocalRing b p)).comp
        MvPolynomial.C)
      (localHomogeneousCoordinates b p) F =
    algebraMap (MvPolynomial (ChartVariables b) ℂ) (ChartLocalRing b p)
      (dehomogenize b F) := by
  rw [dehomogenize, MvPolynomial.eval₂_comp_left]
  congr 1
  funext j
  by_cases hj : j = b
  · simp [localHomogeneousCoordinates, hj]
  · simp [localHomogeneousCoordinates, hj]

/-- The source chart equation becomes the target chart equation multiplied
by the actual invertible denominator to degree `d`. -/
theorem chartTransition_dehomogenize {F : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) (b c : Fin 3) (p : PlanePoint)
    (hb : p.rep b ≠ 0) (hc : p.rep c ≠ 0) :
    chartTransitionToLocalRing b c p hb hc (dehomogenize c F) =
      (↑((localChartDenominatorUnit b c p hb hc)⁻¹) : ChartLocalRing b p) ^ d *
        algebraMap (MvPolynomial (ChartVariables b) ℂ) (ChartLocalRing b p)
          (dehomogenize b F) := by
  let u := localChartDenominatorUnit b c p hb hc
  have hu : (↑(u⁻¹) : ChartLocalRing b p) * localHomogeneousCoordinates b p c = 1 := by
    rw [← localChartDenominatorUnit_val b c p hb hc]
    exact Units.inv_mul u
  change MvPolynomial.eval₂ _
    (fun j : ChartVariables c => (↑(u⁻¹) : ChartLocalRing b p) *
      localHomogeneousCoordinates b p j.val) (dehomogenize c F) = _
  rw [eval₂_dehomogenize _
    (fun j : Fin 3 => (↑(u⁻¹) : ChartLocalRing b p) * localHomogeneousCoordinates b p j) c hu]
  rw [W16.homogeneous_eval₂_scale hF]
  rw [eval₂_localHomogeneousCoordinates]

theorem residueEval_localHomogeneousCoordinates (b : Fin 3) (p : PlanePoint)
    (hb : p.rep b ≠ 0) (j : Fin 3) :
    AffineMultiplicity.residueEval (chartCoordinates b p)
      (localHomogeneousCoordinates b p j) = p.rep j / p.rep b := by
  by_cases hj : j = b
  · subst j
    simp [localHomogeneousCoordinates, hb]
  · simp [localHomogeneousCoordinates, hj, chartCoordinates]

/-- The actual rational substitution sends the target residue point to the
source chart coordinates. This discharges evaluation compatibility. -/
theorem chartTransition_residueEval (b c : Fin 3) (p : PlanePoint)
    (hb : p.rep b ≠ 0) (hc : p.rep c ≠ 0)
    (f : MvPolynomial (ChartVariables c) ℂ) :
    AffineMultiplicity.residueEval (chartCoordinates b p)
      (chartTransitionToLocalRing b c p hb hc f) =
        MvPolynomial.eval (chartCoordinates c p) f := by
  let ρ := AffineMultiplicity.residueEval (chartCoordinates b p)
  let e := chartTransitionToLocalRing b c p hb hc
  let u := localChartDenominatorUnit b c p hb hc
  have hu : ρ (↑u : ChartLocalRing b p) = p.rep c / p.rep b := by
    rw [localChartDenominatorUnit_val]
    exact residueEval_localHomogeneousCoordinates b p hb c
  have he : ρ.comp e = MvPolynomial.eval (chartCoordinates c p) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [ρ, e, chartTransitionToLocalRing]
    · intro j
      simp only [RingHom.comp_apply, e, chartTransitionToLocalRing,
        MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X]
      change ρ ((↑(u⁻¹) : ChartLocalRing b p) *
        localHomogeneousCoordinates b p j.val) = p.rep j.val / p.rep c
      rw [map_mul, map_units_inv, hu,
        residueEval_localHomogeneousCoordinates b p hb j.val]
      rw [mul_comm, ← div_eq_mul_inv, div_div_div_cancel_right₀ hb]
  exact RingHom.congr_fun he f

/-- A coordinate substitution respecting evaluation transports all ideal-power
orders into the kernel of the target evaluation homomorphism. This applies to
rational chart substitutions after mapping into an actual local ring. -/
theorem orderAtLeast_map_into_kernel {σ K R : Type*} [CommRing K] [CommRing R]
    (p : σ → K) (e : MvPolynomial σ K →+* R) (ρ : R →+* K)
    (he : ∀ f, ρ (e f) = MvPolynomial.eval p f)
    (m : ℕ) (f : MvPolynomial σ K)
    (hf : AffineMultiplicity.orderAtLeast p m f) :
    e f ∈ (RingHom.ker ρ) ^ m := by
  have hle : AffineMultiplicity.pointIdeal p ≤ Ideal.comap e (RingHom.ker ρ) := by
    intro g hg
    change ρ (e g) = 0
    rw [he]
    exact (AffineMultiplicity.pointIdeal_mem_iff p g).mp hg
  have hp : f ∈ (Ideal.comap e (RingHom.ker ρ)) ^ m :=
    Ideal.pow_right_mono hle m hf
  exact Ideal.le_comap_pow e m hp

theorem chart_order_transport_via_residue {F : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) (b c : Fin 3) (p : PlanePoint)
    (hb : p.rep b ≠ 0) (hc : p.rep c ≠ 0) (m : ℕ)
    (ρ : ChartLocalRing b p →+* ℂ)
    (hker : RingHom.ker ρ = IsLocalRing.maximalIdeal (ChartLocalRing b p))
    (heval : ∀ f, ρ (chartTransitionToLocalRing b c p hb hc f) =
      MvPolynomial.eval (chartCoordinates c p) f)
    (hf : AffineMultiplicity.orderAtLeast (chartCoordinates c p) m (dehomogenize c F)) :
    AffineMultiplicity.orderAtLeast (chartCoordinates b p) m (dehomogenize b F) := by
  have hmap := orderAtLeast_map_into_kernel (chartCoordinates c p)
    (chartTransitionToLocalRing b c p hb hc) ρ heval m (dehomogenize c F) hf
  rw [hker, chartTransition_dehomogenize hF b c p hb hc] at hmap
  have hunit : IsUnit ((↑((localChartDenominatorUnit b c p hb hc)⁻¹) :
      ChartLocalRing b p) ^ d) :=
    ((localChartDenominatorUnit b c p hb hc)⁻¹).isUnit.pow d
  have hbare := (Ideal.unit_mul_mem_iff_mem
    (IsLocalRing.maximalIdeal (ChartLocalRing b p) ^ m) hunit).mp hmap
  exact (AffineMultiplicity.localOrderAtLeast_iff (chartCoordinates b p) m
    (dehomogenize b F)).mp hbare

/-- Ordinary affine ideal-power orders agree on every projective chart
overlap for a homogeneous form, at every nonnegative order. -/
theorem chart_order_transport {F : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) (b c : Fin 3) (p : PlanePoint)
    (hb : p.rep b ≠ 0) (hc : p.rep c ≠ 0) (m : ℕ)
    (hf : AffineMultiplicity.orderAtLeast (chartCoordinates c p) m (dehomogenize c F)) :
    AffineMultiplicity.orderAtLeast (chartCoordinates b p) m (dehomogenize b F) :=
  chart_order_transport_via_residue hF b c p hb hc m
    (AffineMultiplicity.residueEval (chartCoordinates b p))
    (AffineMultiplicity.ker_residueEval (chartCoordinates b p))
    (chartTransition_residueEval b c p hb hc) hf

theorem multiplicityAtLeast_iff_chart {F : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) (p : PlanePoint) (c : Fin 3) (hc : p.rep c ≠ 0) (m : ℕ) :
    multiplicityAtLeast F p m ↔
      AffineMultiplicity.orderAtLeast (chartCoordinates c p) m (dehomogenize c F) := by
  constructor
  · intro h
    exact h c hc
  · intro h b hb
    exact chart_order_transport hF b c p hb hc m h

/-- Nonzero scalar multiples define the same local multiplicity conditions,
including every nonreduced order. This is the equation-class descent bridge. -/
theorem multiplicityAtLeast_C_mul_iff (a : ℂ) (ha : a ≠ 0)
    (F : MvPolynomial (Fin 3) ℂ) (p : PlanePoint) (m : ℕ) :
    multiplicityAtLeast (MvPolynomial.C a * F) p m ↔ multiplicityAtLeast F p m := by
  constructor
  · intro h c hc
    have hf := h c hc
    rw [dehomogenize_mul, dehomogenize_C] at hf
    exact (AffineMultiplicity.orderAtLeast_nonvanishing_mul_iff
      (chartCoordinates c p) m (dehomogenize c F) (MvPolynomial.C a)
      (by simpa using ha)).mp hf
  · intro h c hc
    rw [dehomogenize_mul, dehomogenize_C]
    exact (AffineMultiplicity.orderAtLeast_nonvanishing_mul_iff
      (chartCoordinates c p) m (dehomogenize c F) (MvPolynomial.C a)
      (by simpa using ha)).mpr (h c hc)

end Nagata.ProjectiveGeometry

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_TaylorMultiplicity
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Translation, Taylor coefficients, and ordinary multiplicity
-/

section

/-! Concrete polynomial coordinate translation and its proved inverse. -/

namespace Nagata.AffineMultiplicity

variable {σ R : Type*} [CommRing R]

theorem eval_zero_translate (p : σ → R) (f : MvPolynomial σ R) :
    MvPolynomial.eval (0 : σ → R) (translateHom p f) = MvPolynomial.eval p f := by
  have h : (MvPolynomial.eval (0 : σ → R)).comp (translateHom p) =
      MvPolynomial.eval p := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    · intro i; simp
  exact RingHom.congr_fun h f

end Nagata.AffineMultiplicity

end

section

/-!
# Genuine finite Taylor coefficients and ideal-power multiplicity
-/

namespace Nagata.AffineMultiplicity

variable {σ R : Type*} [CommRing R]

theorem pointIdeal_zero_eq_idealOfVars :
    pointIdeal (0 : σ → R) = MvPolynomial.idealOfVars σ R := by
  ext f
  rw [pointIdeal_mem_iff, MvPolynomial.eval_zero]
  have h := MvPolynomial.mem_pow_idealOfVars_iff' 1 f
  have h' : f ∈ MvPolynomial.idealOfVars σ R ↔ f.coeff 0 = 0 := by
    simpa [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] using h
  exact h'.symm

/-- Vanishing order at `p` is exactly vanishing of every coefficient below
total degree `m` after the explicit translation `X ↦ X+p`. -/
theorem orderAtLeast_iff_taylor_coeff (p : σ → R) (m : ℕ) (f : MvPolynomial σ R) :
    orderAtLeast p m f ↔
      ∀ a : σ →₀ ℕ, Finsupp.degree a < m → (translateHom p f).coeff a = 0 := by
  have h := orderAtLeast_equiv_iff p (0 : σ → R) (translateEquiv p)
    (fun g => eval_zero_translate p g) m f
  rw [← h]
  unfold orderAtLeast
  rw [pointIdeal_zero_eq_idealOfVars]
  exact MvPolynomial.mem_pow_idealOfVars_iff' m (translateHom p f)

end Nagata.AffineMultiplicity

end

section

/-!
# Ordinary numerical multiplicity of a nonzero affine polynomial

This is the actual minimum total degree of a nonzero translated coefficient.
The definition is independent of the desired Nagata inequality and is given
only for nonzero polynomials; the zero polynomial is not assigned a finite order.
-/

namespace Nagata.AffineMultiplicity

variable {σ R : Type*} [CommRing R]

/-- The baseline lower-bound predicate agrees with the actual numeric order. -/
theorem orderAtLeast_iff_le_ordinaryMultiplicity
    (p : σ → R) (m : ℕ) (f : MvPolynomial σ R) (hf : f ≠ 0) :
    orderAtLeast p m f ↔ m ≤ ordinaryMultiplicity p f hf := by
  rw [orderAtLeast_iff_taylor_coeff, ordinaryMultiplicity, Finset.le_inf'_iff]
  constructor
  · intro h a ha
    exact Nat.le_of_not_gt (fun hlt => (MvPolynomial.mem_support_iff.mp ha) (h a hlt))
  · intro h a hlt
    by_contra hne
    exact (Nat.not_le_of_gt hlt) (h a (MvPolynomial.mem_support_iff.mpr hne))

end Nagata.AffineMultiplicity

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_ProjectiveMultiplicity
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
attribute [-simp] _root_.OAI.Nagata.W16.AssociatedBundle.base_mk _root_.OAI.Nagata.W16.AssociatedBundle.base_vectorOfBase _root_.OAI.Nagata.W16.AssociatedBundle.fiberCoordinate_mk _root_.OAI.Nagata.W16.AssociatedBundle.fiberCoordinate_vectorOfBase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Ordinary projective multiplicity of homogeneous equations; Homogeneous equations up to scalar association
-/

section

/-!
# Projective classes of nonzero homogeneous plane equations

The parameter space is the actual projectivization of the vector space of
degree-`d` homogeneous ternary complex polynomials. Equations are identified
only by nonzero constant multiples, not by equality of their zero sets. Thus
nonreduced equations retain their principal ideals and their local orders.
-/

noncomputable section

namespace Nagata.W16

open Nagata.ProjectiveGeometry

theorem classOfForm_representative {d : ℕ} (C : PlaneEquationClass d) :
    classOfForm (classRepresentative C) = C := by
  exact Projectivization.mk_rep C

/-- This equality criterion identifies equations only by units of `ℂ`. -/
theorem classOfForm_eq_iff {d : ℕ} (F G : NonzeroHomogeneousForm d) :
    classOfForm F = classOfForm G ↔
      ∃ a : ℂˣ, MvPolynomial.C (a : ℂ) * G.polynomial = F.polynomial := by
  unfold classOfForm
  rw [Projectivization.mk_eq_mk_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    have h := congrArg (fun v : HomogeneousFormSpace d => v.val) ha
    simpa [formVector, Units.smul_def, MvPolynomial.smul_eq_C_mul] using h
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    apply Subtype.ext
    simpa [formVector, Units.smul_def, MvPolynomial.smul_eq_C_mul] using ha

end Nagata.W16

end
end

section

/-! # Numerical ordinary multiplicity on the genuine projective plane

The number is the minimum nonzero Taylor degree in an actual affine chart.
The chart transport theorem proves it is independent of the chosen containing
chart. It does not encode any degree bound or Nagata inequality.
-/

noncomputable section

namespace Nagata.ProjectiveGeometry

theorem multiplicityAtLeast_iff_le_formOrdinaryMultiplicity {d : ℕ}
    (F : W16.NonzeroHomogeneousForm d) (p : PlanePoint) (m : ℕ) :
    multiplicityAtLeast F.polynomial p m ↔ m ≤ formOrdinaryMultiplicity F p := by
  let c := Classical.choose (chart_exists p)
  have hc : p.rep c ≠ 0 := Classical.choose_spec (chart_exists p)
  exact (multiplicityAtLeast_iff_chart F.homogeneous p c hc m).trans
    (AffineMultiplicity.orderAtLeast_iff_le_ordinaryMultiplicity
      (chartCoordinates c p) m (dehomogenize c F.polynomial)
      (W16.dehomogenize_ne_zero F.homogeneous F.nonzero c))

end Nagata.ProjectiveGeometry

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_EffectiveCurves
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
attribute [-simp] _root_.OAI.Nagata.W16.AssociatedBundle.base_mk _root_.OAI.Nagata.W16.AssociatedBundle.base_vectorOfBase _root_.OAI.Nagata.W16.AssociatedBundle.fiberCoordinate_mk _root_.OAI.Nagata.W16.AssociatedBundle.fiberCoordinate_vectorOfBase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Effective cycles, their equations, and equation-independent degrees
-/

section

/-! Exact compatibility between polynomial associates, prime-ideal cycles,
and projective classes of homogeneous equations. -/
noncomputable section
namespace Nagata.Workers.W10
open Nagata.Workers.W30 Nagata.W16 MvPolynomial

/-- Every polynomial unit over C is exactly a nonzero constant scalar. -/
theorem ternary_unit_eq_C (u : TernaryPolynomialˣ) :
    ∃ a : ℂˣ, (u : TernaryPolynomial) = MvPolynomial.C (a : ℂ) := by
  have hu := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (unit_polynomial_totalDegree u)
  have ha : (u : TernaryPolynomial).coeff 0 ≠ 0 := by
    intro hz
    apply u.ne_zero
    rw [hu, hz, MvPolynomial.C_0]
  exact ⟨Units.mk0 _ ha, hu⟩

/-- Association is precisely equality up to nonzero complex scalar, including
for reducible and nonreduced polynomials. -/
theorem associated_iff_complex_unit (F G : TernaryPolynomial) :
    Associated F G ↔ ∃ a : ℂˣ, MvPolynomial.C (a : ℂ) * G = F := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := h.symm
    obtain ⟨a, ha⟩ := ternary_unit_eq_C u
    exact ⟨a, by simpa only [ha, mul_comm] using hu⟩
  · rintro ⟨a, rfl⟩
    exact associated_unit_mul_left G (MvPolynomial.C (a : ℂ)) (a.isUnit.map MvPolynomial.C)

/-- Associated nonzero equations have equal actual total degrees. -/
theorem associated_totalDegree_eq {F G : TernaryPolynomial} (hF : F ≠ 0)
    (h : Associated F G) : F.totalDegree = G.totalDegree := by
  obtain ⟨u, rfl⟩ := h
  rw [MvPolynomial.totalDegree_mul_of_isDomain hF u.ne_zero, unit_polynomial_totalDegree, add_zero]

/-- The full ideal cycle identifies exactly the projective equation class at a
fixed degree, not merely the underlying set of zeros. -/
theorem classOfForm_eq_iff_idealCycle {d : ℕ} (F G : NonzeroHomogeneousForm d) :
    classOfForm F = classOfForm G ↔ equationIdealCycle F.polynomial = equationIdealCycle G.polynomial := by
  rw [classOfForm_eq_iff, equationIdealCycle_eq_iff F.nonzero G.nonzero,
    associated_iff_complex_unit]

end Nagata.Workers.W10

end
end

section

noncomputable section
namespace Nagata.Workers.W10
open Nagata.Workers.W30 Nagata.W16 MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Replacing a form by the chosen representative of its projective class
preserves the entire ideal cycle, including every repeated-factor weight. -/
theorem equationIdealCycle_classRepresentative {d : ℕ} (F : NonzeroHomogeneousForm d) :
    equationIdealCycle (classRepresentative (classOfForm F)).polynomial = equationIdealCycle F.polynomial :=
  (classOfForm_eq_iff_idealCycle _ _).mp (classOfForm_representative (classOfForm F))

@[simp] theorem curveOfEquation_curveEquationClass (C : EffectivePlaneCurve) :
    curveOfEquation (curveEquationClass C) = C := by
  apply Subtype.ext
  change equationIdealCycle (classRepresentative (classOfForm (curveForm C))).polynomial = C.val
  rw [equationIdealCycle_classRepresentative]
  exact curveEquation_idealCycle C

/-- Even across degrees, equal ideal cycles identify precisely the same positive
projective equation class. -/
theorem curveOfEquation_injective : Function.Injective curveOfEquation := by
  rintro ⟨d, hd, F⟩ ⟨e, he, G⟩ h
  have hcycle : equationIdealCycle (classRepresentative F).polynomial =
      equationIdealCycle (classRepresentative G).polynomial := congrArg Subtype.val h
  have hassoc := (equationIdealCycle_eq_iff (classRepresentative F).nonzero
    (classRepresentative G).nonzero).mp hcycle
  have hde : d = e := by
    rw [← representative_totalDegree F, ← representative_totalDegree G]
    exact associated_totalDegree_eq (classRepresentative F).nonzero hassoc
  subst e
  have hFG : F = G := by
    calc
      F = classOfForm (classRepresentative F) := (classOfForm_representative F).symm
      _ = classOfForm (classRepresentative G) := (classOfForm_eq_iff_idealCycle _ _).mpr hcycle
      _ = G := classOfForm_representative G
  subst G
  rfl

@[simp] theorem curveEquationClass_curveOfEquation (E : PositivePlaneEquation) :
    curveEquationClass (curveOfEquation E) = E := by
  apply curveOfEquation_injective
  exact curveOfEquation_curveEquationClass (curveOfEquation E)

end Nagata.Workers.W10

end
end

section

noncomputable section
namespace Nagata.Workers.W10
open Nagata.Workers.W30 Nagata.W16 Nagata.ProjectiveGeometry

/-- Any nonzero equation with this full ideal cycle differs from the chosen
equation by an actual nonzero complex scalar. -/
theorem curveEquation_associated (C : EffectivePlaneCurve) {F : TernaryPolynomial}
    (hF : F ≠ 0) (hcycle : equationIdealCycle F = C.val) :
    Associated (curveEquation C) F :=
  (equationIdealCycle_eq_iff (curveEquation_nonzero C) hF).mp
    ((curveEquation_idealCycle C).trans hcycle.symm)

theorem curveMultiplicityAtLeast_iff_equation (C : EffectivePlaneCurve) {F : TernaryPolynomial}
    (hF : F ≠ 0) (hcycle : equationIdealCycle F = C.val) (p : PlanePoint) (m : ℕ) :
    curveMultiplicityAtLeast C p m ↔ multiplicityAtLeast F p m := by
  obtain ⟨a, ha⟩ := (associated_iff_complex_unit _ _).mp (curveEquation_associated C hF hcycle)
  unfold curveMultiplicityAtLeast
  rw [← ha]
  exact multiplicityAtLeast_C_mul_iff (a : ℂ) a.ne_zero F p m

@[simp] theorem curveOfEquation_degree (E : PositivePlaneEquation) :
    curveDegree (curveOfEquation E) = E.degree := by
  have he := congrArg PositivePlaneEquation.degree (curveEquationClass_curveOfEquation E)
  exact he

end Nagata.Workers.W10

end
end

section

noncomputable section
namespace Nagata.Workers.W10
open Nagata.Workers.W30 Nagata.W16

@[simp] theorem curveOfForm_cycle {d : ℕ} (F : NonzeroHomogeneousForm d) (hd : 0 < d) :
    (curveOfForm F hd).val = equationIdealCycle F.polynomial :=
  equationIdealCycle_classRepresentative F

@[simp] theorem curveOfForm_degree {d : ℕ} (F : NonzeroHomogeneousForm d) (hd : 0 < d) :
    curveDegree (curveOfForm F hd) = d :=
  curveOfEquation_degree ⟨d, hd, classOfForm F⟩

end Nagata.Workers.W10

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_CycleMultiplicity
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Products, cycles, and ordinary multiplicity invariants
-/

section

noncomputable section
open scoped BigOperators
namespace Nagata.W15
open Nagata.Workers.W10 Nagata.Workers.W30 Nagata.ProjectiveGeometry

theorem curveMultiplicityAtLeast_iff_le_ordinaryMultiplicity
    (C : EffectivePlaneCurve) (p : PlanePoint) (m : ℕ) :
    curveMultiplicityAtLeast C p m ↔ m ≤ curveOrdinaryMultiplicity C p :=
  multiplicityAtLeast_iff_le_formOrdinaryMultiplicity (curveForm C) p m

end Nagata.W15

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_Nagata
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Nagata's inequality for very general complex plane configurations; Equivalence of homogeneous-coordinate and effective-cycle statements
-/

section

noncomputable section
namespace Nagata.Workers.W10
open Nagata.ProjectiveGeometry Nagata.W16
open scoped BigOperators

/-- Both full statements use exactly the same simultaneous exceptional union.
The proof transports degree and all local orders through the proved cycle bridge. -/
theorem fullNagata_iff_effectiveCurves : Nagata.FullNagata ↔ FullNagataCurves := by
  constructor
  · intro h r hr
    obtain ⟨E, hclosed, hnonempty, hbound⟩ := h r hr
    refine ⟨E, hclosed, hnonempty, ?_⟩
    intro p hp C m hm
    exact hbound p hp (curveDegree C) (curveDegree_pos C)
      (curveEquation C) (curveEquation_nonzero C) (curveEquation_homogeneous C) m hm
  · intro h r hr
    obtain ⟨E, hclosed, hnonempty, hbound⟩ := h r hr
    refine ⟨E, hclosed, hnonempty, ?_⟩
    intro p hp d hd F hF hhom m hm
    let form : NonzeroHomogeneousForm d := ⟨F, hhom, hF⟩
    let C := curveOfForm form hd
    have hcycle : Nagata.Workers.W30.equationIdealCycle F = C.val :=
      (curveOfForm_cycle form hd).symm
    have hmult : ∀ i, curveMultiplicityAtLeast C (p.val i) (m i) := by
      intro i
      exact (curveMultiplicityAtLeast_iff_equation C hF hcycle (p.val i) (m i)).mpr (hm i)
    have hb := hbound p hp C m hmult
    simpa only [C, curveOfForm_degree] using hb

end Nagata.Workers.W10

end
end

section

noncomputable section
namespace Nagata.Workers.W10
open Nagata.ProjectiveGeometry
open scoped BigOperators

theorem fullNagataCurves_iff_ordinary : FullNagataCurves ↔ FullNagataEffectiveCurves := by
  unfold FullNagataCurves FullNagataEffectiveCurves
  simp only [Nagata.W15.curveMultiplicityAtLeast_iff_le_ordinaryMultiplicity]

theorem fullNagata_iff_genuineEffectiveCurves :
    Nagata.FullNagata ↔ FullNagataEffectiveCurves :=
  fullNagata_iff_effectiveCurves.trans fullNagataCurves_iff_ordinary

end Nagata.Workers.W10

end
end

section

/-!
# Nagata conjecture for every number of very general complex plane points

Effective curves below are genuine nonzero finite cycles of homogeneous prime
plane ideals. Their degree and ordinary local multiplicities are independent
of the representing equation. Repeated components retain their coefficients.
The coordinate formulation is proved equivalent to this statement.
-/
noncomputable section
namespace Nagata
open ProjectiveGeometry
open scoped BigOperators

/-- One countable proper closed exceptional union works simultaneously for all
nonzero effective plane curves and all unequal nonnegative multiplicities. -/
theorem nagata_conjecture_oai :
    ∀ r : ℕ, 10 ≤ r →
      ∃ E : ℕ → Set (OrderedDistinctPoints r),
        (∀ n, IsConfigurationZariskiClosed (E n) ∧ E n ≠ Set.univ) ∧
        (∃ p : OrderedDistinctPoints r, ∀ n, p ∉ E n) ∧
        ∀ p : OrderedDistinctPoints r, (∀ n, p ∉ E n) →
          ∀ C : Workers.W10.EffectivePlaneCurve, ∀ m : Fin r → ℕ,
            (∀ i, m i ≤ W15.curveOrdinaryMultiplicity C (p.val i)) →
            (∑ i, (m i : ℝ)) <
              (Workers.W10.curveDegree C : ℝ) * Real.sqrt (r : ℝ) :=
  Workers.W10.fullNagata_iff_genuineEffectiveCurves.mp nagata_conjecture_coordinates


end Nagata

end
end

end OAI
end

theorem solution : type_of% @OAI.Nagata.nagata_conjecture_oai := @OAI.Nagata.nagata_conjecture_oai
