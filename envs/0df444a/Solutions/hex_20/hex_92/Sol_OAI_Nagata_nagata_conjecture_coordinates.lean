-- Prove2me | solution 1 for OAI.Nagata.nagata_conjecture_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T09:58:03.470158+00:00
-- url     : https://prove2.me/submissions/6e3fa8f7-88a9-417e-8fc1-988a23816713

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
import Theorems.hex_c9.hex_d9.Thm_OAI_Nagata_W13_fullNagata_of_genuine_source_construction

section
-- module Solutions.OAIQ540NAG.Compat
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
/-- Mathlib d13f23b's `MvPolynomial.monomial_mul_monomial`; ours is `MvPolynomial.monomial_mul`. -/
theorem _root_.MvPolynomial.monomial_mul_monomial {σ R : Type*} [CommSemiring R] {s s' : σ →₀ ℕ}
    {a b : R} : MvPolynomial.monomial s a * MvPolynomial.monomial s' b =
      MvPolynomial.monomial (s + s') (a * b) := MvPolynomial.monomial_mul
end OAICompat434

end OAI
end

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

/-- Taking a power scales every affine multiplicity lower bound. -/
theorem orderAtLeast_pow {p : σ → K} {m : ℕ} {f : MvPolynomial σ K}
    (hf : orderAtLeast p m f) (N : ℕ) : orderAtLeast p (m * N) (f ^ N) := by
  change f ^ N ∈ pointIdeal p ^ (m * N)
  rw [pow_mul]
  exact Ideal.pow_mem_pow hf N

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

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_AnalyticFactorization
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Analytic factorization, punctured identities, and holomorphic divisibility
-/

section

/-! Identity-principle zero-product results on the actual punctured complex
plane. Connectedness and nonemptiness are proved for that precise domain. -/

namespace Nagata.W19

theorem puncturedPlane_eq_exp_range : {z : ℂ | z ≠ 0} = Set.range Complex.exp := by
  ext z
  constructor
  · intro hz
    exact ⟨Complex.log z, Complex.exp_log hz⟩
  · rintro ⟨w, rfl⟩
    exact Complex.exp_ne_zero w

theorem puncturedPlane_isConnected : IsConnected {z : ℂ | z ≠ 0} := by
  rw [puncturedPlane_eq_exp_range]
  exact isConnected_range Complex.continuous_exp

theorem holomorphic_punctured_mul_zero (f g : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f {z : ℂ | z ≠ 0})
    (hg : DifferentiableOn ℂ g {z : ℂ | z ≠ 0})
    (hfg : ∀ z, z ≠ 0 → f z * g z = 0) :
    (∀ z, z ≠ 0 → f z = 0) ∨ (∀ z, z ≠ 0 → g z = 0) := by
  have ho : IsOpen {z : ℂ | z ≠ 0} := isOpen_ne
  exact (hf.analyticOnNhd ho).eq_zero_or_eq_zero_of_mul_eq_zero
    (hg.analyticOnNhd ho) hfg puncturedPlane_isConnected.isPreconnected

end Nagata.W19

end

section

/-! Polynomial evaluations in actual holomorphic section-cover functions.
The resulting zero-product alternative is the analytic input for primality
of the polynomial relation ideal; no function-domain property is assumed. -/

namespace Nagata.W19

theorem differentiableOn_polynomial_eval {σ : Type*} {U : Set ℂ}
    (s : σ → ℂ → ℂ) (hs : ∀ i, DifferentiableOn ℂ (s i) U)
    (P : MvPolynomial σ ℂ) :
    DifferentiableOn ℂ (fun z => MvPolynomial.eval (fun i => s i z) P) U := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using differentiableOn_const a
  | add P Q hP hQ =>
    simp only [map_add]
    exact hP.add hQ
  | mul_X P i hP =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hP.mul (hs i)

theorem polynomial_eval_punctured_mul_zero {σ : Type*}
    (s : σ → ℂ → ℂ) (hs : ∀ i, DifferentiableOn ℂ (s i) {z : ℂ | z ≠ 0})
    (P Q : MvPolynomial σ ℂ)
    (hPQ : ∀ z, z ≠ 0 → MvPolynomial.eval (fun i => s i z) (P * Q) = 0) :
    (∀ z, z ≠ 0 → MvPolynomial.eval (fun i => s i z) P = 0) ∨
      (∀ z, z ≠ 0 → MvPolynomial.eval (fun i => s i z) Q = 0) := by
  apply holomorphic_punctured_mul_zero
    (fun z => MvPolynomial.eval (fun i => s i z) P)
    (fun z => MvPolynomial.eval (fun i => s i z) Q)
    (differentiableOn_polynomial_eval s hs P) (differentiableOn_polynomial_eval s hs Q)
  intro z hz
  simpa only [map_mul] using hPQ z hz

end Nagata.W19

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_AnalyticScaling
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Analytic jet composition, normal scaling, and normal velocity limits; Preservation of local order by variable analytic units
-/

section

/-!
# Analytic Taylor order and local coordinate changes

`HasAnalyticOrderAtLeast` refers to an actual convergent local multilinear
power-series expansion, with every coefficient of degree below m zero.
The expansion is existential: multilinear expansions need not be
symmetric or unique, unlike their diagonal homogeneous polynomials.
-/

noncomputable section
namespace Nagata.Workers.W28

open scoped Topology

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Low Taylor coefficients of the outer series remain zero after substitution. -/
theorem comp_coeff_eq_zero_below
    (q : FormalMultilinearSeries 𝕜 F G) (p : FormalMultilinearSeries 𝕜 E F)
    (m : ℕ) (hq : ∀ n < m, q n = 0) :
    ∀ n < m, (q.comp p) n = 0 := by
  intro n hn
  ext v
  simp only [FormalMultilinearSeries.comp, sum_apply,
    FormalMultilinearSeries.compAlongComposition_apply,
    zero_apply]
  apply Finset.sum_eq_zero
  intro c hc
  rw [hq c.length (lt_of_le_of_lt c.length_le hn)]
  rfl

/-- Analytic substitution preserves the lower bound on Taylor order. -/
theorem HasAnalyticOrderAtLeast.comp {g : F → G} {f : E → F} {x : E} {m : ℕ}
    (hg : HasAnalyticOrderAtLeast (𝕜 := 𝕜) g (f x) m)
    (hf : AnalyticAt 𝕜 f x) :
    HasAnalyticOrderAtLeast (𝕜 := 𝕜) (g ∘ f) x m := by
  obtain ⟨q, hq, hzero⟩ := hg
  obtain ⟨p, hp⟩ := hf
  exact ⟨q.comp p, hq.comp hp, comp_coeff_eq_zero_below q p m hzero⟩

/-- Taylor vanishing depends only on the actual local function germ. -/
theorem HasAnalyticOrderAtLeast.congr {f g : E → F} {x : E} {m : ℕ}
    (hf : HasAnalyticOrderAtLeast (𝕜 := 𝕜) f x m)
    (hfg : f =ᶠ[𝓝 x] g) : HasAnalyticOrderAtLeast (𝕜 := 𝕜) g x m := by
  obtain ⟨p, hp, hzero⟩ := hf
  exact ⟨p, hp.congr hfg, hzero⟩

/-- A genuine local analytic coordinate change preserves and reflects Taylor
order, provided its actual inverse is analytic at the marked image. -/
theorem analytic_order_comp_local_chart_iff
    (e : OpenPartialHomeomorph E F) (x : E) (hx : x ∈ e.source)
    (he : AnalyticAt 𝕜 e x) (hei : AnalyticAt 𝕜 e.symm (e x))
    (f : F → G) (m : ℕ) :
    HasAnalyticOrderAtLeast (𝕜 := 𝕜) (f ∘ e) x m ↔
      HasAnalyticOrderAtLeast (𝕜 := 𝕜) f (e x) m := by
  constructor
  · intro h
    have hcenter : HasAnalyticOrderAtLeast (𝕜 := 𝕜) (f ∘ e) (e.symm (e x)) m := by
      simpa only [e.left_inv hx] using h
    have hc := hcenter.comp hei
    apply hc.congr
    exact (e.eventually_right_inverse' hx).mono fun y hy => by
      change f (e (e.symm y)) = f y
      rw [hy]
  · intro h
    exact h.comp he

end Nagata.Workers.W28

end
end

section

noncomputable section
namespace Nagata.Workers.W28
open scoped Topology

/-- The actual nonlinear defining equation has divided normal displacement
converging to its actual derivative applied to the chosen affine velocity. -/
theorem normal_equation_affine_velocity_limit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (G : E → ℂ) (L : E →L[ℂ] ℂ) (p V : E)
    (hG : HasFDerivAt G L p) (hp : G p = 0) :
    Filter.Tendsto (fun s : ℂ => s⁻¹ * G (p + s • V)) (𝓝[≠] 0) (𝓝 (L V)) := by
  have hm : HasDerivAt (fun s : ℂ => p + s • V) V 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const V).const_add p
  have hd : HasDerivAt (fun s : ℂ => G (p + s • V)) (L V) 0 := by
    have hh : HasFDerivAt G L (p + (0 : ℂ) • V) := by simpa using hG
    exact hh.comp_hasDerivAt 0 hm
  simpa only [zero_add, zero_smul, add_zero, hp, sub_zero, smul_eq_mul] using
    hd.tendsto_slope_zero

end Nagata.Workers.W28

end
end

section

namespace Nagata.VariableUnitOrder
open scoped Topology
open Nagata.Workers.W28

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Every coefficient of a bilinear expansion at (a,0) vanishes on vectors
whose second component is zero. -/
theorem bilinear_series_zero_second (b : ℂ →L[ℂ] ℂ →L[ℂ] ℂ) (a : ℂ)
    (n : ℕ) (v : Fin n → ℂ × ℂ) (hv : ∀ i, (v i).2 = 0) :
    b.fpowerSeriesBilinear (a, 0) n v = 0 := by
  rcases n with _ | _ | _ | n
  · simp [ContinuousLinearMap.fpowerSeriesBilinear]
  · simp [ContinuousLinearMap.fpowerSeriesBilinear, ContinuousLinearMap.coe_deriv₂, hv]
  · simp [ContinuousLinearMap.fpowerSeriesBilinear, hv]
  · rfl

/-- Product composition coefficients below m vanish when the second series
has no coefficients below m; this is a formal multilinear-series calculation. -/
theorem product_series_coeff_zero (b : ℂ →L[ℂ] ℂ →L[ℂ] ℂ) (a : ℂ)
    (p q : FormalMultilinearSeries ℂ E ℂ) (m : ℕ)
    (hq : ∀ n < m, q n = 0) :
    ∀ n < m, ((b.fpowerSeriesBilinear (a, 0)).comp (p.prod q)) n = 0 := by
  intro n hn
  ext v
  simp only [FormalMultilinearSeries.comp, sum_apply,
    FormalMultilinearSeries.compAlongComposition_apply, zero_apply]
  apply Finset.sum_eq_zero
  intro c hc
  apply bilinear_series_zero_second
  intro i
  change q (c.blocksFun i) (v ∘ c.embedding i) = 0
  rw [hq _ (lt_of_le_of_lt (c.blocksFun_le i) hn)]
  rfl

/-- Multiplying by any actual analytic function preserves the lower Taylor-order bound. -/
theorem analytic_order_mul_left {u f : E → ℂ} {x : E} {m : ℕ}
    (hu : AnalyticAt ℂ u x)
    (hf : HasAnalyticOrderAtLeast (𝕜 := ℂ) f x m) :
    HasAnalyticOrderAtLeast (𝕜 := ℂ) (fun y => u y * f y) x m := by
  obtain ⟨p, hp⟩ := hu
  obtain ⟨q, hq, hqzero⟩ := hf
  by_cases hm : m = 0
  · subst m
    obtain ⟨r, hr⟩ := hp.analyticAt.mul hq.analyticAt
    exact ⟨r, hr, by intro n hn; omega⟩
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    have hfx : f x = 0 := by
      rw [← hq.coeff_zero (fun i => Fin.elim0 i), hqzero 0 hmpos]
      rfl
    let b : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.mul ℂ ℂ
    have hb := b.hasFPowerSeriesAt_bilinear (u x, f x)
    have hc := hb.comp (f := fun y : E => (u y, f y)) (hp.prod hq)
    rw [hfx] at hc
    exact ⟨(b.fpowerSeriesBilinear (u x, 0)).comp (p.prod q), hc,
      product_series_coeff_zero b (u x) p q m hqzero⟩

/-- The source's variable holomorphic-unit multiplication preserves and reflects
ordinary analytic Taylor order. This includes the factor Pi(z)^(-m). -/
theorem analytic_order_unit_mul_iff {u f : E → ℂ} {x : E} (m : ℕ)
    (hu : AnalyticAt ℂ u x) (hu0 : u x ≠ 0) :
    HasAnalyticOrderAtLeast (𝕜 := ℂ) (fun y => u y * f y) x m ↔
      HasAnalyticOrderAtLeast (𝕜 := ℂ) f x m := by
  constructor
  · intro h
    have hi := analytic_order_mul_left (hu.inv hu0) h
    apply hi.congr
    filter_upwards [hu.continuousAt.eventually_ne hu0] with y hy
    simp [hy]
  · exact analytic_order_mul_left hu

end Nagata.VariableUnitOrder

end

section

noncomputable section
namespace Nagata.Workers.W28

theorem analyticNormalScale_analyticAt (s : ℂ) (x : ℂ × ℂ) :
    AnalyticAt ℂ (analyticNormalScale s) x := by
  have hh := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt x).const_smul (c := s)
  exact ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt x).prod (by
    simpa only [Pi.smul_def, smul_eq_mul, ContinuousLinearMap.coe_snd'] using hh)

end Nagata.Workers.W28

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_AnalyticJets
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Analytic scalar families, moving jets, and cofinite jet limits
-/

section

/-!
# Cofinite parameter specialization of actual derivative jets
-/

namespace Nagata.Workers.W17

open Filter
open scoped Topology

variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜]
    [TopologicalSpace V] [T2Space V] [Zero V]

/-- Local version: only a neighborhood of the limiting parameter is needed. -/
theorem continuous_value_zero_of_eventually_cofinite
    (f : 𝕜 → V) (x : 𝕜) (exceptional : Finset 𝕜)
    (hf : ContinuousAt f x)
    (hzero : ∀ᶠ s in 𝓝 x, s ∉ exceptional → f s = 0) : f x = 0 := by
  have he : ∀ᶠ s in 𝓝[≠] x, s ∉ exceptional :=
    exceptional.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite x)
  have hlocal : ∀ᶠ s in 𝓝[≠] x, s ∉ exceptional → f s = 0 :=
    hzero.filter_mono nhdsWithin_le_nhds
  have hz : f =ᶠ[𝓝[≠] x] fun _ => 0 :=
    (he.and hlocal).mono fun s hs => hs.2 hs.1
  exact tendsto_nhds_unique_of_eventuallyEq
    (hf.mono_left nhdsWithin_le_nhds) tendsto_const_nhds hz

variable {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The source application: the holomorphic family and its jet identities
need only hold near the limiting parameter outside finitely many values. -/
theorem local_cofinite_moving_derivative_jets
    (family : 𝕜 → E → F) (center : 𝕜 → E) (x : 𝕜)
    (exceptional : Finset 𝕜) (m : Nat)
    (hcontinuous : ∀ n < m,
      ContinuousAt (fun s => iteratedFDeriv 𝕜 n (family s) (center s)) x)
    (hjets : ∀ᶠ s in 𝓝 x, s ∉ exceptional → ∀ n < m,
      iteratedFDeriv 𝕜 n (family s) (center s) = 0) :
    ∀ n < m, iteratedFDeriv 𝕜 n (family x) (center x) = 0 := by
  intro n hn
  exact continuous_value_zero_of_eventually_cofinite
    (fun s => iteratedFDeriv 𝕜 n (family s) (center s)) x exceptional
    (hcontinuous n hn) (hjets.mono fun s hs hE => hs hE n hn)

end Nagata.Workers.W17

end

section

/-! Vanishing derivatives imply genuine Taylor order in characteristic zero.
Multilinear expansions need not be symmetric; only their diagonals are forced
zero. Erasing those low diagonal-zero maps produces the required expansion. -/

noncomputable section
namespace Nagata.Workers.W17
open Nagata.Workers.W28

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- The diagonal of a Taylor coefficient vanishes when its derivative does. -/
theorem powerSeries_diagonal_zero_of_iteratedFDeriv_zero
    {f : E → F} {x : E} {p : FormalMultilinearSeries 𝕜 E F} {n : ℕ}
    (hp : HasFPowerSeriesAt f p x) (hn : iteratedFDeriv 𝕜 n f x = 0) (v : E) :
    p n (fun _ => v) = 0 := by
  obtain ⟨r, hr⟩ := hp
  have he := hr.iteratedFDeriv_eq_sum_of_completeSpace (fun _ : Fin n => v)
  have hz : n.factorial • p n (fun _ => v) = 0 := by
    simpa only [hn, zero_apply, Finset.sum_const,
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin] using he.symm
  have hz' : (n.factorial : 𝕜) • p n (fun _ => v) = 0 := by
    simpa only [Nat.cast_smul_eq_nsmul] using hz
  exact (smul_eq_zero.mp hz').resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

/-- Actual analytic derivatives detect the existential convergent Taylor order. -/
theorem analytic_order_of_iteratedFDeriv_zero
    {f : E → F} {x : E} (hf : AnalyticAt 𝕜 f x) (m : ℕ)
    (hz : ∀ n < m, iteratedFDeriv 𝕜 n f x = 0) :
    HasAnalyticOrderAtLeast (𝕜 := 𝕜) f x m := by
  obtain ⟨p, r, hp⟩ := hf
  let q : FormalMultilinearSeries 𝕜 E F := fun n => if n < m then 0 else p n
  have hnorm : ∀ n, ‖q n‖ ≤ ‖p n‖ := by
    intro n
    by_cases hn : n < m
    · simp [q, hn]
    · simp [q, hn]
  have hdiag : ∀ n v, q n (fun _ => v) = p n (fun _ => v) := by
    intro n v
    by_cases hn : n < m
    · simp [q, hn, powerSeries_diagonal_zero_of_iteratedFDeriv_zero
        hp.hasFPowerSeriesAt (hz n hn) v]
    · simp [q, hn]
  refine ⟨q, ⟨r, ?_⟩, ?_⟩
  · refine ⟨hp.r_le.trans (FormalMultilinearSeries.radius_le_of_le hnorm), hp.r_pos, ?_⟩
    intro y hy
    simpa only [hdiag] using hp.hasSum hy
  · intro n hn
    simp [q, hn]

end Nagata.Workers.W17

end
end

section

/-!
# Removing a nonzero scalar from analytic order conditions

This is the analytic order step used after dividing the substituted family
by s^u for a fixed nonzero parameter s. It uses actual convergent multilinear
power-series expansions and does not assume a multiplicity invariance field.
-/

namespace Nagata.Workers.W17

open Nagata.Workers.W28

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Multiplication by a constant preserves lower Taylor order. -/
theorem analytic_order_const_smul {f : E → F} {x : E} {m : Nat}
    (hf : HasAnalyticOrderAtLeast (𝕜 := 𝕜) f x m) (c : 𝕜) :
    HasAnalyticOrderAtLeast (𝕜 := 𝕜) (c • f) x m := by
  obtain ⟨p, hp, hz⟩ := hf
  refine ⟨c • p, hp.const_smul, ?_⟩
  intro n hn
  simp [hz n hn]

/-- A nonzero scalar preserves and reflects analytic Taylor order. -/
theorem analytic_order_const_smul_iff (f : E → F) (x : E) (m : Nat)
    (c : 𝕜) (hc : c ≠ 0) :
    HasAnalyticOrderAtLeast (𝕜 := 𝕜) (c • f) x m ↔
      HasAnalyticOrderAtLeast (𝕜 := 𝕜) f x m := by
  constructor
  · intro h
    have hi := analytic_order_const_smul h c⁻¹
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using hi
  · intro h
    exact analytic_order_const_smul h c

/-- Scalar multiplication of a scalar-valued section in a local frame. -/
theorem analytic_order_const_mul_iff (f : E → 𝕜) (x : E) (m : Nat)
    (c : 𝕜) (hc : c ≠ 0) :
    HasAnalyticOrderAtLeast (𝕜 := 𝕜) (fun y => c * f y) x m ↔
      HasAnalyticOrderAtLeast (𝕜 := 𝕜) f x m :=
  analytic_order_const_smul_iff f x m c hc

end Nagata.Workers.W17

end

section

/-!
# Continuity of derivative jets in a joint analytic family

The derivatives here are taken in the fiber variable only. Parameterized
Fréchet differentiation proves that they depend smoothly on both variables,
so a continuous moving center gives precisely the continuity needed for the
cofinite central-limit theorem. No derivative-continuity field is assumed.
-/

namespace Nagata.Workers.W17

open scoped ContDiff

variable {𝕜 P E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Fiber-variable iterated derivatives of a jointly smooth family are
jointly smooth, proved by parameterized differentiation. -/
theorem contDiffAt_parameter_iteratedFDeriv
    (family : P → E → F) (p : P × E)
    (hf : ContDiffAt 𝕜 ∞ (Function.uncurry family) p) (n : Nat) :
    ContDiffAt 𝕜 ∞ (fun q : P × E => iteratedFDeriv 𝕜 n (family q.1) q.2) p := by
  induction n with
  | zero =>
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def,
      LinearIsometryEquiv.coe_coe'', Function.uncurry_def] using
      hf.continuousLinearMap_comp
        ((continuousMultilinearCurryFin0 𝕜 E F).symm :
          F →L[𝕜] E [×0]→L[𝕜] F)
  | succ n ih =>
    have hprojection : ContDiffAt 𝕜 ∞
        (fun q : (P × E) × E => (q.1.1, q.2)) (p, p.2) :=
      contDiffAt_fst.fst.prodMk contDiffAt_snd
    have hjoint : ContDiffAt 𝕜 ∞
        (fun q : (P × E) × E => iteratedFDeriv 𝕜 n (family q.1.1) q.2) (p, p.2) :=
      by
        have ih' : ContDiffAt 𝕜 ∞
            (fun q : P × E => iteratedFDeriv 𝕜 n (family q.1) q.2) (p.1, p.2) := by
          simpa only [Prod.eta] using ih
        simpa only [Function.comp_def] using ih'.comp (p, p.2) hprojection
    have hd : ContDiffAt 𝕜 ∞
        (fun q : P × E => fderiv 𝕜 (iteratedFDeriv 𝕜 n (family q.1)) q.2) p :=
      hjoint.fderiv contDiffAt_snd (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
    simpa only [iteratedFDeriv_succ_eq_comp_left, Function.comp_def] using
      (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (n + 1) => E) F).symm.contDiff.contDiffAt.comp
        p hd

/-- Joint analyticity supplies continuity of all ordinary fiber jets along
any continuous moving center. -/
theorem analytic_moving_derivative_continuousAt [CompleteSpace F]
    (family : P → E → F) (center : P → E) (s₀ : P)
    (hf : AnalyticAt 𝕜 (Function.uncurry family) (s₀, center s₀))
    (hc : ContinuousAt center s₀) (n : Nat) :
    ContinuousAt (fun s => iteratedFDeriv 𝕜 n (family s) (center s)) s₀ := by
  have hpartial : ContinuousAt
      (fun q : P × E => iteratedFDeriv 𝕜 n (family q.1) q.2) (s₀, center s₀) :=
    (contDiffAt_parameter_iteratedFDeriv family (s₀, center s₀) hf.contDiffAt n).continuousAt
  have hcurve : ContinuousAt (fun s : P => (s, center s)) s₀ :=
    continuousAt_id.prodMk hc
  simpa only [Function.comp_def] using hpartial.comp (f := fun s : P => (s, center s)) hcurve

/-- Thus actual cofinite jet vanishing specializes in a jointly analytic
family without any separately assumed derivative-continuity hypothesis. -/
theorem analytic_local_cofinite_moving_derivative_jets [CompleteSpace F]
    (family : 𝕜 → E → F) (center : 𝕜 → E) (s₀ : 𝕜)
    (exceptional : Finset 𝕜) (m : Nat)
    (hf : AnalyticAt 𝕜 (Function.uncurry family) (s₀, center s₀))
    (hc : ContinuousAt center s₀)
    (hjets : ∀ᶠ s in nhds s₀, s ∉ exceptional → ∀ n < m,
      iteratedFDeriv 𝕜 n (family s) (center s) = 0) :
    ∀ n < m, iteratedFDeriv 𝕜 n (family s₀) (center s₀) = 0 := by
  exact local_cofinite_moving_derivative_jets family center s₀ exceptional m
    (fun n _ => analytic_moving_derivative_continuousAt family center s₀ hf hc n) hjets

end Nagata.Workers.W17

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_PolynomialJets
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Two-generator ideal powers, monomial membership, and polynomial jet ideals
-/

section

/-!
# Membership in a monomial ideal
-/

namespace Nagata.Workers.W30

open MvPolynomial
open scoped Pointwise

variable {σ R : Type*} [CommRing R]

/-- A polynomial lies in a monomial ideal iff each support exponent dominates
one of the generating exponents. -/
theorem mem_monomial_span_iff {p : MvPolynomial σ R} {s : Set (σ →₀ ℕ)} :
    p ∈ Ideal.span ((fun a => monomial a (1 : R)) '' s) ↔
      ∀ a ∈ p.support, ∃ g ∈ s, g ≤ a := by
  classical
  let J : Ideal (MvPolynomial σ R) :=
    { carrier := {f | ∀ a ∈ f.support, ∃ g ∈ s, g ≤ a}
      add_mem' {x y} hx hy a ha :=
        (Finset.mem_union.mp (Finsupp.support_add ha)).elim (hx a) (hy a)
      zero_mem' := by simp
      smul_mem' x y hy a ha := by
        change a ∈ (x*y).support at ha
        obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (support_mul x y ha)
        obtain ⟨g,hg,hgv⟩ := hy v hv
        exact ⟨g,hg,hgv.trans (le_add_of_nonneg_left zero_le)⟩ }
  change _ ↔ p ∈ J
  constructor
  · suffices Ideal.span ((fun a => monomial a (1 : R)) '' s) ≤ J from @this p
    rw [Ideal.span_le]
    rintro _ ⟨g,hg,rfl⟩ a ha
    have heq : a = g := Finset.mem_singleton.mp (support_monomial_subset ha)
    exact ⟨g,hg,heq ▸ le_rfl⟩
  · intro hp
    rw [p.as_sum]
    apply Submodule.sum_mem _
    intro a ha
    obtain ⟨g,hg,hga⟩ := hp a ha
    obtain ⟨c,hc⟩ := le_iff_exists_add.mp hga
    have hgen : monomial g (1:R) ∈ Ideal.span ((fun a => monomial a (1:R)) '' s) :=
      Ideal.subset_span ⟨g,hg,rfl⟩
    have hprod := Ideal.mul_mem_left _ (monomial c (p.coeff a)) hgen
    simpa [monomial_mul_monomial, hc, add_comm] using hprod

end Nagata.Workers.W30

end

section

/-!
# The monomial exponent arithmetic behind `(x^q,y)^m`
-/

namespace Nagata.Workers.W30

/-- A generator divides precisely when the exponent escapes the finite jet region. -/
theorem generatorDivides_iff {q m ell b : Nat} :
    GeneratorDivides q m ell b ↔ m ≤ b ∨ q * (m - b) ≤ ell := by
  constructor
  · rintro ⟨k, hkm, hell, hkb⟩
    right
    have hsub : m - b ≤ m - k := by omega
    exact Nat.le_trans (Nat.mul_le_mul_left q hsub) hell
  · rintro (hmb | hell)
    · exact ⟨m, Nat.le_refl m, by simp, hmb⟩
    · by_cases hbm : b ≤ m
      · exact ⟨b, hbm, hell, Nat.le_refl b⟩
      · exact ⟨m, Nat.le_refl m, by simp, by omega⟩

/-- The complement of the monomial-generator divisibility region is exactly
`I={(ell,b):b < m,ell<q*(m-b)}` from the manuscript. -/
theorem not_generatorDivides_iff {q m ell b : Nat} :
    ¬ GeneratorDivides q m ell b ↔ b < m ∧ ell < q * (m - b) := by
  rw [generatorDivides_iff]
  omega

end Nagata.Workers.W30

end

section

/-! An explicit generator formula for a power of a two-generated ideal. -/

namespace Nagata.Workers.W30

open scoped Pointwise

variable {A : Type*} [CommRing A]

/-- The products of `m` choices from `{x,y}` are precisely `x^(m-k)*y^k`. -/
theorem pair_set_pow (x y : A) (m : ℕ) :
    ({x,y} : Set A) ^ m = {z | ∃ k ≤ m, z = x ^ (m - k) * y ^ k} := by
  induction m with
  | zero =>
    ext z
    simp
  | succ m ih =>
    rw [pow_succ, ih]
    ext z
    simp only [Set.mem_mul, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, ⟨k, hk, rfl⟩, c, hc, rfl⟩
      rcases hc with rfl | rfl
      · refine ⟨k, by omega, ?_⟩
        have hsub : m + 1 - k = (m - k) + 1 := by omega
        rw [hsub, pow_succ]
        ac_rfl
      · refine ⟨k + 1, by omega, ?_⟩
        rw [Nat.add_sub_add_right, pow_succ]
        ac_rfl
    · rintro ⟨k, hk, rfl⟩
      cases k with
      | zero =>
        refine ⟨x ^ m * y ^ 0, ⟨0, Nat.zero_le m, by simp⟩, x, Or.inl rfl, ?_⟩
        simp [pow_succ]
      | succ k =>
        refine ⟨x ^ (m - k) * y ^ k, ⟨k, by omega, rfl⟩, y, Or.inr rfl, ?_⟩
        rw [Nat.add_sub_add_right, pow_succ]
        ac_rfl

/-- Exact generating set for the genuine ideal power. -/
theorem pair_ideal_pow (x y : A) (m : ℕ) :
    (Ideal.span {x,y}) ^ m =
      Ideal.span {z | ∃ k ≤ m, z = x ^ (m - k) * y ^ k} := by
  rw [Ideal.span, Submodule.span_pow, pair_set_pow]

end Nagata.Workers.W30

end

section

namespace Nagata.Workers.W30

lemma exponentPair_eta (a : Fin 2 →₀ ℕ) : exponentPair (a 0) (a 1) = a := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simp

lemma exponentPair_le_iff {ell b : ℕ} {a : Fin 2 →₀ ℕ} :
    exponentPair ell b ≤ a ↔ ell ≤ a 0 ∧ b ≤ a 1 := by
  constructor
  · intro h
    exact ⟨by simpa using h 0, by simpa using h 1⟩
  · rintro ⟨h0,h1⟩ i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using h0
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      simpa using h1

end Nagata.Workers.W30

end

section

/-! The actual ideal `(X^q,Y)^m` and its finite coefficient conditions. -/

namespace Nagata.Workers.W30

open MvPolynomial

variable {R : Type*} [CommRing R]

lemma monomial_exponentPair (ell b : ℕ) :
    (monomial (exponentPair ell b) 1 : Bivariate R) = X 0 ^ ell * X 1 ^ b := by
  rw [exponentPair, monomial_add_single, ← X_pow_eq_monomial]

/-- The ordinary power ideal is exactly the monomial ideal with these generators. -/
theorem collisionIdeal_eq_monomial_span (q m : ℕ) :
    collisionIdeal R q m =
      Ideal.span ((fun a => monomial a (1 : R)) '' collisionGenerators q m) := by
  rw [collisionIdeal, pair_ideal_pow]
  congr 1
  ext p
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨exponentPair (q * (m-k)) k, ⟨k,hk,rfl⟩, ?_⟩
    simp only [monomial_exponentPair, pow_mul]
  · rintro ⟨a, ⟨k,hk,rfl⟩, rfl⟩
    exact ⟨k,hk, by simp only [monomial_exponentPair, pow_mul]⟩

lemma exists_collisionGenerator_le_iff (q m : ℕ) (a : Fin 2 →₀ ℕ) :
    (∃ g ∈ collisionGenerators q m, g ≤ a) ↔ GeneratorDivides q m (a 0) (a 1) := by
  constructor
  · rintro ⟨g, ⟨k,hk,rfl⟩, hle⟩
    exact ⟨k,hk,(exponentPair_le_iff.mp hle).1,(exponentPair_le_iff.mp hle).2⟩
  · rintro ⟨k,hk,h0,h1⟩
    exact ⟨exponentPair (q*(m-k)) k, ⟨k,hk,rfl⟩, exponentPair_le_iff.mpr ⟨h0,h1⟩⟩

/-- Membership in the genuine ideal power is the support divisibility criterion. -/
theorem mem_collisionIdeal_iff_support (q m : ℕ) (p : Bivariate R) :
    p ∈ collisionIdeal R q m ↔
      ∀ a ∈ p.support, GeneratorDivides q m (a 0) (a 1) := by
  rw [collisionIdeal_eq_monomial_span, mem_monomial_span_iff]
  simp only [exists_collisionGenerator_le_iff]

/-- The exact coefficient-vanishing characterization of `(X^q,Y)^m`.
No positive-parameter assumption is needed, including the zero ideal-power case. -/
theorem mem_collisionIdeal_iff_coefficients (q m : ℕ) (p : Bivariate R) :
    p ∈ collisionIdeal R q m ↔
      ∀ b < m, ∀ ell < q * (m-b), p.coeff (exponentPair ell b) = 0 := by
  rw [mem_collisionIdeal_iff_support]
  constructor
  · intro h b hb ell hell
    by_contra hne
    have hm := h (exponentPair ell b) (mem_support_iff.mpr hne)
    exact (not_generatorDivides_iff.mpr ⟨hb,hell⟩) (by simpa using hm)
  · intro h a ha
    by_contra hn
    obtain ⟨hb,hell⟩ := not_generatorDivides_iff.mp hn
    have heq := h (a 1) hb (a 0) hell
    rw [exponentPair_eta] at heq
    exact (mem_support_iff.mp ha) heq

end Nagata.Workers.W30

end

section

/-! The ordinary bivariate maximal-ideal specialization of the collision ideal. -/

namespace Nagata.Workers.W30

open MvPolynomial

variable {R : Type*} [CommRing R]

lemma range_X_fin_two :
    Set.range (X : Fin 2 → Bivariate R) = {X 0, X 1} := by
  ext p
  constructor
  · rintro ⟨i,rfl⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Or.inl rfl
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩

/-- Membership in the ordinary origin maximal ideal to power `m` is exactly
vanishing of every coefficient of total degree less than `m`. -/
theorem mem_originIdeal_pow_iff (m : ℕ) (p : Bivariate R) :
    p ∈ (Ideal.span (Set.range (X : Fin 2 → Bivariate R))) ^ m ↔
      ∀ ell b : ℕ, ell + b < m → p.coeff (exponentPair ell b) = 0 := by
  have hbase := mem_collisionIdeal_iff_coefficients (R := R) 1 m p
  simp only [collisionIdeal, pow_one, Nat.one_mul, range_X_fin_two] at hbase ⊢
  rw [hbase]
  constructor
  · intro h ell b hlt
    exact h b (by omega) ell (by omega)
  · intro h b hb ell hell
    exact h ell b (by omega)

end Nagata.Workers.W30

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

namespace Nagata.AffineMultiplicity

variable {σ R : Type*} [CommRing R]

/-- Actual polynomial evaluation intertwines coordinate translation with
translation of the input point, at every point, not only at the origin. -/
theorem eval_translate (p x : σ → R) (f : MvPolynomial σ R) :
    MvPolynomial.eval x (translateHom p f) = MvPolynomial.eval (x + p) f := by
  have h : (MvPolynomial.eval x).comp (translateHom p) =
      MvPolynomial.eval (x + p) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    · intro i; simp
  exact RingHom.congr_fun h f

end Nagata.AffineMultiplicity

end

section

namespace Nagata.AffineMultiplicity

variable {R : Type*} [CommRing R]

theorem pointIdeal_finTwo_zero :
    pointIdeal (0 : Fin 2 → R) =
      Ideal.span (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) R)) := by
  ext f
  rw [pointIdeal_mem_iff, MvPolynomial.eval_zero]
  change f.coeff 0 = 0 ↔ _
  have h := Nagata.Workers.W30.mem_originIdeal_pow_iff 1 f
  simp only [pow_one] at h
  rw [h]
  constructor
  · intro hf ell b hlt
    have he : ell = 0 := by omega
    have hb : b = 0 := by omega
    subst ell
    subst b
    simpa [Nagata.Workers.W30.exponentPair] using hf
  · intro hf
    simpa [Nagata.Workers.W30.exponentPair] using hf 0 0 (by decide)

/-- Exact ordinary multiplicity criterion for a plane polynomial, including
mixed Taylor coefficients and order zero. -/
theorem orderAtLeast_finTwo_iff_taylor_coeff
    (p : Fin 2 → R) (m : ℕ) (f : MvPolynomial (Fin 2) R) :
    orderAtLeast p m f ↔ ∀ ell b : ℕ, ell + b < m →
      (translateHom p f).coeff (Nagata.Workers.W30.exponentPair ell b) = 0 := by
  have h := orderAtLeast_equiv_iff p (0 : Fin 2 → R) (translateEquiv p)
    (fun g => eval_zero_translate p g) m f
  rw [← h]
  unfold orderAtLeast
  rw [pointIdeal_finTwo_zero]
  exact Nagata.Workers.W30.mem_originIdeal_pow_iff m (translateHom p f)

end Nagata.AffineMultiplicity

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_AnalyticTaylor
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Polynomial Taylor expansions and analytic multiplicity
-/

section

/-! Explicit genuine Taylor expansions for bivariate monomials. Each monomial
is a continuous multilinear product composed with a coordinate-repetition map,
so its expansion has only its actual total-degree term. -/

noncomputable section
namespace Nagata.Workers.W28
open scoped BigOperators

private theorem analytic_order_zero (m : ℕ) :
    HasAnalyticOrderAtLeast (𝕜 := ℂ) (fun _ : ℂ × ℂ => (0 : ℂ)) 0 m := by
  refine ⟨constFormalMultilinearSeries ℂ (ℂ × ℂ) 0, hasFPowerSeriesAt_const, ?_⟩
  intro n hn
  cases n <;> ext v <;> rfl

private theorem analytic_order_add {f g : ℂ × ℂ → ℂ} {m : ℕ}
    (hf : HasAnalyticOrderAtLeast (𝕜 := ℂ) f 0 m)
    (hg : HasAnalyticOrderAtLeast (𝕜 := ℂ) g 0 m) :
    HasAnalyticOrderAtLeast (𝕜 := ℂ) (f + g) 0 m := by
  obtain ⟨p, hp, hz⟩ := hf
  obtain ⟨q, hq, hqz⟩ := hg
  refine ⟨p + q, hp.add hq, ?_⟩
  intro n hn
  simp [hz n hn, hqz n hn]

theorem analytic_order_const_smul {f : ℂ × ℂ → ℂ} {m : ℕ}
    (hf : HasAnalyticOrderAtLeast (𝕜 := ℂ) f 0 m) (c : ℂ) :
    HasAnalyticOrderAtLeast (𝕜 := ℂ) (c • f) 0 m := by
  obtain ⟨p, hp, hz⟩ := hf
  refine ⟨c • p, hp.const_smul, ?_⟩
  intro n hn
  simp [hz n hn]

/-- A bivariate monomial has a convergent power series with every coefficient
below its total degree zero. -/
theorem monomial_hasAnalyticOrderAtLeast (a b m : ℕ) (hm : m ≤ a + b) :
    HasAnalyticOrderAtLeast (𝕜 := ℂ)
      (fun x : ℂ × ℂ => x.1 ^ a * x.2 ^ b) 0 m := by
  let q := ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin (a + b)) ℂ
  let u : (ℂ × ℂ) →L[ℂ] (Fin (a + b) → ℂ) :=
    ContinuousLinearMap.pi (fun i =>
      if i.val < a then ContinuousLinearMap.fst ℂ ℂ ℂ else ContinuousLinearMap.snd ℂ ℂ ℂ)
  have hq : HasFPowerSeriesAt q q.toFormalMultilinearSeries (u 0) := by
    simpa only [map_zero] using q.hasFiniteFPowerSeriesOnBall.toHasFPowerSeriesOnBall.hasFPowerSeriesAt
  have hfun : (q ∘ u) = (fun x : ℂ × ℂ => x.1 ^ a * x.2 ^ b) := by
    funext x
    simp only [q, u, Function.comp_apply, ContinuousMultilinearMap.mkPiAlgebra_apply,
      ContinuousLinearMap.pi_apply]
    rw [Fin.prod_univ_add]
    simp
  refine ⟨q.toFormalMultilinearSeries.compContinuousLinearMap u, ?_, ?_⟩
  · rw [← hfun]
    exact hq.compContinuousLinearMap
  · intro n hn
    have hne : a + b ≠ n := by omega
    ext v
    simp [FormalMultilinearSeries.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.toFormalMultilinearSeries, hne]

/-- Finite sums of actual analytic Taylor expansions with the same vanishing
range retain that range. -/
theorem analytic_order_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℂ × ℂ → ℂ) (m : ℕ)
    (hf : ∀ i ∈ s, HasAnalyticOrderAtLeast (𝕜 := ℂ) (f i) 0 m) :
    HasAnalyticOrderAtLeast (𝕜 := ℂ) (fun x => ∑ i ∈ s, f i x) 0 m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analytic_order_zero m
  | @insert i s hi ih =>
      have hsum := analytic_order_add (hf i (Finset.mem_insert_self i s))
        (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
      simpa only [Finset.sum_insert hi, Pi.add_def] using hsum

end Nagata.Workers.W28

end
end

section

noncomputable section
namespace Nagata.Workers.W28
open scoped BigOperators

/-- The actual low-degree coefficient criterion for a centered bivariate
polynomial yields a genuine convergent Taylor expansion with those terms zero. -/
theorem eval_hasAnalyticOrderAtLeast_of_coeff
    (P : MvPolynomial (Fin 2) ℂ) (m : ℕ)
    (hcoeff : ∀ ell b, ell + b < m → P.coeff (Nagata.Workers.W30.exponentPair ell b) = 0) :
    HasAnalyticOrderAtLeast (𝕜 := ℂ)
      (fun x : ℂ × ℂ => MvPolynomial.eval (fun i => if i = 0 then x.1 else x.2) P) 0 m := by
  have hterm (d : Fin 2 →₀ ℕ) (hd : d ∈ P.support) :
      HasAnalyticOrderAtLeast (𝕜 := ℂ)
        (fun x : ℂ × ℂ => P.coeff d * (x.1 ^ d 0 * x.2 ^ d 1)) 0 m := by
    have hdegree : m ≤ d 0 + d 1 := by
      have hnonzero : P.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
      have hnot : ¬d 0 + d 1 < m := by
        intro h
        apply hnonzero
        simpa only [Nagata.Workers.W30.exponentPair_eta] using hcoeff (d 0) (d 1) h
      omega
    simpa only [Pi.smul_def, smul_eq_mul] using
      analytic_order_const_smul (monomial_hasAnalyticOrderAtLeast (d 0) (d 1) m hdegree) (P.coeff d)
  have hsum := analytic_order_finset_sum P.support
    (fun d (x : ℂ × ℂ) => P.coeff d * (x.1 ^ d 0 * x.2 ^ d 1)) m hterm
  convert hsum using 1
  all_goals try with_reducible_and_instances rfl
  funext x
  rw [MvPolynomial.eval_eq']
  simp [Fin.prod_univ_two]

end Nagata.Workers.W28

end
end

section

noncomputable section
namespace Nagata.Workers.W28

/-- The actual polynomial evaluated on the affine complex plane has the
analytic Taylor vanishing forced by its actual maximal-ideal-power order. -/
theorem polynomial_order_implies_analytic_order
    (P : MvPolynomial (Fin 2) ℂ) (p : ℂ × ℂ) (m : ℕ)
    (hP : Nagata.AffineMultiplicity.orderAtLeast
      (fun i : Fin 2 => if i = 0 then p.1 else p.2) m P) :
    HasAnalyticOrderAtLeast (𝕜 := ℂ)
      (fun x : ℂ × ℂ => MvPolynomial.eval (fun i => if i = 0 then x.1 else x.2) P) p m := by
  let pv : Fin 2 → ℂ := fun i => if i = 0 then p.1 else p.2
  have hc := (Nagata.AffineMultiplicity.orderAtLeast_finTwo_iff_taylor_coeff pv m P).mp hP
  obtain ⟨q, hq, hz⟩ := eval_hasAnalyticOrderAtLeast_of_coeff
    (Nagata.AffineMultiplicity.translateHom pv P) m hc
  refine ⟨q, ?_, hz⟩
  have hs := hq.comp_sub p
  simp only [zero_add] at hs
  apply hs.congr
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [Nagata.AffineMultiplicity.eval_translate]
    apply congrArg (fun v : Fin 2 → ℂ => MvPolynomial.eval v P)
    funext i
    by_cases hi : i = 0 <;> simp [pv, hi]

end Nagata.Workers.W28

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_FrechetMultiplicity
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Frechet derivatives, transverse jets, and analytic multiplicity
-/

section

/-!
# Analytic Taylor-derivative form of multiplicity descent

The hypotheses use the total Fréchet derivatives. Their vanishing implies
the univariate jet condition after restriction to a transverse line.
-/
namespace Nagata.W19

open scoped Topology
open Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- One constant directional derivative lowers total Taylor vanishing order by at most one. -/
theorem directional_derivative_taylor_vanishing
    {H : E → ℂ} {p : E} (hH : AnalyticAt ℂ H p) (v : E) (m : ℕ)
    (hvan : ∀ n < m, iteratedFDeriv ℂ n H p = 0) :
    ∀ n, n + 1 < m →
      iteratedFDeriv ℂ n (fun z => fderiv ℂ H z v) p = 0 := by
  intro n hn
  have hz : iteratedFDeriv ℂ n (fderiv ℂ H) p = 0 := by
    apply norm_eq_zero.mp
    rw [norm_iteratedFDeriv_fderiv, hvan (n + 1) hn, norm_zero]
  change iteratedFDeriv ℂ n ((ContinuousLinearMap.apply ℂ ℂ v) ∘ fderiv ℂ H) p = 0
  rw [(ContinuousLinearMap.apply ℂ ℂ v).iteratedFDeriv_comp_left
    (hH.fderiv.contDiffAt (n := (n : WithTop ℕ∞))) le_rfl, hz]
  ext w
  simp

theorem directionalIterate_analyticAt {H : E → ℂ} {p : E}
    (hH : AnalyticAt ℂ H p) (v : E) (b : ℕ) :
    AnalyticAt ℂ (directionalIterate v b H) p := by
  induction b generalizing H with
  | zero => exact hH
  | succ b ih =>
    apply ih
    exact ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hH.fderiv

/-- Any number of directional derivatives reduces the total Taylor order by at most that number. -/
theorem directionalIterate_taylor_vanishing {H : E → ℂ} {p : E}
    (hH : AnalyticAt ℂ H p) (v : E) (m b : ℕ)
    (hvan : ∀ n < m, iteratedFDeriv ℂ n H p = 0) :
    ∀ n, n + b < m → iteratedFDeriv ℂ n (directionalIterate v b H) p = 0 := by
  induction b generalizing H m with
  | zero => simpa [directionalIterate] using hvan
  | succ b ih =>
    have ha : AnalyticAt ℂ (fun z => fderiv ℂ H z v) p :=
      ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hH.fderiv
    have hv : ∀ n < m - 1, iteratedFDeriv ℂ n (fun z => fderiv ℂ H z v) p = 0 := by
      intro n hn
      exact directional_derivative_taylor_vanishing hH v m hvan n (by omega)
    intro n hn
    exact ih ha (m - 1) hv n (by omega)

/-- Analytic pullback preserves vanishing of total Taylor derivatives. -/
theorem analytic_pullback_taylor_vanishing
    [CompleteSpace E]
    {H : E → ℂ} {p : ℂ} {γ : ℂ → E}
    (hH : AnalyticAt ℂ H (γ p)) (hγ : AnalyticAt ℂ γ p)
    (m : ℕ) (hvan : ∀ n < m, iteratedFDeriv ℂ n H (γ p) = 0) :
    ∀ n < m, iteratedFDeriv ℂ n (H ∘ γ) p = 0 := by
  intro n hn
  rw [iteratedFDeriv_comp (hH.contDiffAt (n := (n : WithTop ℕ∞)))
    (hγ.contDiffAt (n := (n : WithTop ℕ∞))) le_rfl]
  unfold FormalMultilinearSeries.taylorComp
  apply Finset.sum_eq_zero
  intro c _
  ext
  simp only [FormalMultilinearSeries.compAlongOrderedFinpartition_apply, ftaylorSeries]
  rw [hvan c.length (lt_of_le_of_lt c.length_le hn)]
  simp

/-- The Taylor-derivative form of ordinary bivariate multiplicity yields the
required univariate analytic order after transverse differentiation. -/
theorem transverse_restriction_order_of_total_taylor_vanishing
    {H : (ℂ × ℂ) → ℂ} (ξ : ℂ)
    (hH : AnalyticAt ℂ H (ξ, 0)) (m b : ℕ)
    (hvan : ∀ n < m, iteratedFDeriv ℂ n H (ξ, 0) = 0) :
    (m - b : ℕ) ≤ analyticOrderAt
      (fun x => directionalIterate (0, 1) b H (x, 0)) ξ := by
  let G := directionalIterate (0, 1) b H
  have hG : AnalyticAt ℂ G (ξ, 0) := directionalIterate_analyticAt hH (0, 1) b
  have hγ : AnalyticAt ℂ (fun x : ℂ => (x, (0 : ℂ))) ξ := by fun_prop
  apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hG.comp (f := fun x : ℂ => (x, (0 : ℂ))) (x := ξ) hγ)).mpr
  intro n hn
  rw [iteratedDeriv_eq_iteratedFDeriv]
  have hv : ∀ j < m - b, iteratedFDeriv ℂ j G (ξ, 0) = 0 := by
    intro j hj
    exact directionalIterate_taylor_vanishing hH (0, 1) m b hvan j (by omega)
  have hz := analytic_pullback_taylor_vanishing (γ := fun x : ℂ => (x, (0 : ℂ))) (p := ξ) hG hγ (m - b) hv n hn
  simpa only [Function.comp_def, zero_apply] using congrArg (fun L => L (fun _ => (1 : ℂ))) hz

/-- Repeated transverse Fréchet differentiation is the ordinary repeated
one-variable derivative in the second coordinate. -/
theorem directionalIterate_vertical_eq_iteratedDeriv
    {H : (ℂ × ℂ) → ℂ} {x y : ℂ} (hH : AnalyticAt ℂ H (x, y)) (b : ℕ) :
    directionalIterate (0, 1) b H (x, y) =
      iteratedDeriv b (fun t => H (x, t)) y := by
  induction b generalizing H with
  | zero => simp [directionalIterate]
  | succ b ih =>
    let G : (ℂ × ℂ) → ℂ := fun z => fderiv ℂ H z (0, 1)
    have hG : AnalyticAt ℂ G (x, y) := by
      change AnalyticAt ℂ ((ContinuousLinearMap.apply ℂ ℂ ((0, 1) : ℂ × ℂ)) ∘
        fderiv ℂ H) (x, y)
      exact ((ContinuousLinearMap.apply ℂ ℂ ((0, 1) : ℂ × ℂ)).analyticAt _).comp hH.fderiv
    have hc : ContinuousAt (fun t : ℂ => (x, t)) y := by fun_prop
    have hev : ∀ᶠ t in 𝓝 y, AnalyticAt ℂ H (x, t) :=
      hc.tendsto.eventually hH.eventually_analyticAt
    have heq : (fun t => deriv (fun u => H (x, u)) t) =ᶠ[𝓝 y]
        (fun t => G (x, t)) := by
      filter_upwards [hev] with t ht
      have hline : HasDerivAt (fun u : ℂ => (x, u)) (0, 1) t :=
        by simpa using ((hasFDerivAt_const (𝕜 := ℂ) x t).prodMk
          (hasFDerivAt_id t)).hasDerivAt
      exact (ht.differentiableAt.hasFDerivAt.comp_hasDerivAt t hline).deriv
    change directionalIterate (0, 1) b G (x, y) = _
    rw [ih hG, iteratedDeriv_succ']
    exact (Filter.EventuallyEq.iteratedDeriv_eq b heq).symm

/-- Actual transverse iterated derivatives satisfy the collision order bound
from total Fréchet Taylor vanishing, including identically zero functions. -/
theorem transverse_iteratedDeriv_order_of_total_taylor_vanishing
    {H : (ℂ × ℂ) → ℂ} (ξ : ℂ)
    (hH : AnalyticAt ℂ H (ξ, 0)) (m b : ℕ)
    (hvan : ∀ n < m, iteratedFDeriv ℂ n H (ξ, 0) = 0) :
    (m - b : ℕ) ≤ analyticOrderAt
      (fun x => iteratedDeriv b (fun y => H (x, y)) 0) ξ := by
  have hc : ContinuousAt (fun x : ℂ => (x, (0 : ℂ))) ξ := by fun_prop
  have hev : ∀ᶠ x in 𝓝 ξ, AnalyticAt ℂ H (x, 0) :=
    hc.tendsto.eventually hH.eventually_analyticAt
  have heq : (fun x => directionalIterate (0, 1) b H (x, 0)) =ᶠ[𝓝 ξ]
      (fun x => iteratedDeriv b (fun y => H (x, y)) 0) := by
    filter_upwards [hev] with x hx
    exact directionalIterate_vertical_eq_iteratedDeriv hx b
  rw [← analyticOrderAt_congr heq]
  exact transverse_restriction_order_of_total_taylor_vanishing ξ hH m b hvan

end Nagata.W19

end

section

namespace Nagata.W19

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem derivSeries_coeff_zero
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (P : FormalMultilinearSeries ℂ E F) (n : ℕ) (hzero : P (n + 1) = 0) :
    P.derivSeries n = 0 := by
  have hz' : ∀ j, j = n + 1 → P j = 0 := by
    intro j hj
    subst j
    exact hzero
  have hz : P (1 + n) = 0 := hz' (1 + n) (Nat.add_comm 1 n)
  ext v w
  simp [FormalMultilinearSeries.derivSeries,
    ContinuousLinearMap.compFormalMultilinearSeries_apply,
    FormalMultilinearSeries.changeOriginSeries,
    FormalMultilinearSeries.changeOriginSeriesTerm, hz]

private theorem iteratedFDeriv_zero_of_series_coeff (n : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
      {H : E → F} {p : E} {P : FormalMultilinearSeries ℂ E F},
      HasFPowerSeriesAt H P p → P n = 0 → iteratedFDeriv ℂ n H p = 0 := by
  induction n with
  | zero =>
    intro F _ _ _ H p P hP hzero
    ext v
    simpa [hzero] using (hP.coeff_zero v).symm
  | succ n ih =>
    intro F _ _ _ H p P hP hzero
    obtain ⟨r, hr⟩ := hP
    have hd : P.derivSeries n = 0 := derivSeries_coeff_zero P n hzero
    have hi := ih (F := E →L[ℂ] F) hr.fderiv.hasFPowerSeriesAt hd
    apply norm_eq_zero.mp
    rw [← norm_iteratedFDeriv_fderiv, hi, norm_zero]

/-- Vanishing actual convergent power-series coefficients implies vanishing
of total derivatives below that order. -/
theorem total_taylor_vanishing_of_powerSeries
    {H : E → ℂ} {p : E} {P : FormalMultilinearSeries ℂ E ℂ}
    (hP : HasFPowerSeriesAt H P p) (m : ℕ) (hzero : ∀ n < m, P n = 0) :
    ∀ n < m, iteratedFDeriv ℂ n H p = 0 := by
  intro n hn
  exact iteratedFDeriv_zero_of_series_coeff n hP (hzero n hn)

/-- Ordinary analytic power-series multiplicity gives the transverse order
needed by the moving-center collision theorem. -/
theorem transverse_iteratedDeriv_order_of_powerSeries
    {H : (ℂ × ℂ) → ℂ} {P : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ}
    (ξ : ℂ) (hP : HasFPowerSeriesAt H P (ξ, 0))
    (m b : ℕ) (hzero : ∀ n < m, P n = 0) :
    (m - b : ℕ) ≤ analyticOrderAt
      (fun x => iteratedDeriv b (fun y => H (x, y)) 0) ξ := by
  apply transverse_iteratedDeriv_order_of_total_taylor_vanishing ξ ⟨P, hP⟩ m b
  exact total_taylor_vanishing_of_powerSeries hP m hzero

end Nagata.W19

end

section

namespace Nagata.W19
open scoped Topology
open Filter

/-- Transverse derivatives restricted to the horizontal line are analytic. -/
theorem analyticAt_transverse_iteratedDeriv
    {H : (ℂ × ℂ) → ℂ} (ξ : ℂ) (hH : AnalyticAt ℂ H (ξ, 0)) (b : ℕ) :
    AnalyticAt ℂ (fun x => iteratedDeriv b (fun y => H (x, y)) 0) ξ := by
  have hγ : AnalyticAt ℂ (fun x : ℂ => (x, (0 : ℂ))) ξ := by fun_prop
  have hG := (directionalIterate_analyticAt hH (0, 1) b).comp
    (f := fun x : ℂ => (x, (0 : ℂ))) (x := ξ) hγ
  apply hG.congr
  have hev : ∀ᶠ x in 𝓝 ξ, AnalyticAt ℂ H (x, 0) :=
    hγ.continuousAt.tendsto.eventually hH.eventually_analyticAt
  filter_upwards [hev] with x hx
  exact directionalIterate_vertical_eq_iteratedDeriv hx b

end Nagata.W19

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_RationalKernels
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Rational polynomial kernels and normalization without cancellation
-/

section

/-!
# Noncancellation in the lowest normal weight
-/

namespace Nagata.W18

open scoped BigOperators

/-- On a fixed diagonal `α + j α = u`, the normal exponent determines `α`. -/
theorem exponent_injective_on_diagonal (s : Finset ℕ) (j : ℕ → ℕ) (u : ℕ)
    (hweight : ∀ a ∈ s, a + j a = u) :
    Set.InjOn j (↑s : Set ℕ) := by
  intro a ha b hb hab
  apply @Nat.add_right_cancel a (j a) b
  calc
    a + j a = u := hweight a ha
    _ = b + j b := (hweight b hb).symm
    _ = b + j a := congrArg (fun n => b + n) hab.symm

/-- A sum of monomials with distinct exponents retains each selected coefficient. -/
theorem coefficient_of_injective_monomial_sum {R : Type*} [Semiring R]
    (s : Finset ℕ) (j : ℕ → ℕ) (c : ℕ → R)
    (hinj : Set.InjOn j (↑s : Set ℕ)) (a : ℕ) (ha : a ∈ s) :
    (∑ b ∈ s, Polynomial.monomial (j b) (c b)).coeff (j a) = c a := by
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single a]
  · exact Polynomial.coeff_monomial_same _ _
  · intro b hb hba
    apply Polynomial.coeff_monomial_of_ne
    intro hab
    exact hba (hinj hb ha hab.symm)
  · intro h
    exact (h ha).elim

/-- One nonzero coefficient suffices for noncancellation when exponents are distinct. -/
theorem injective_monomial_sum_ne_zero {R : Type*} [Semiring R]
    (s : Finset ℕ) (j : ℕ → ℕ) (c : ℕ → R)
    (hinj : Set.InjOn j (↑s : Set ℕ))
    (hcoeff : ∃ a ∈ s, c a ≠ 0) :
    (∑ b ∈ s, Polynomial.monomial (j b) (c b)) ≠ 0 := by
  obtain ⟨a, ha, hca⟩ := hcoeff
  intro hz
  apply hca
  calc
    c a = (∑ b ∈ s, Polynomial.monomial (j b) (c b)).coeff (j a) :=
      (coefficient_of_injective_monomial_sum s j c hinj a ha).symm
    _ = 0 := by rw [hz, Polynomial.coeff_zero]

/-- The exact finite noncancellation step used after choosing the minimum weight. -/
theorem diagonal_monomial_sum_ne_zero {R : Type*} [Semiring R]
    (s : Finset ℕ) (j : ℕ → ℕ) (c : ℕ → R) (u : ℕ)
    (hweight : ∀ a ∈ s, a + j a = u)
    (hne : s.Nonempty) (hcoeff : ∀ a ∈ s, c a ≠ 0) :
    (∑ b ∈ s, Polynomial.monomial (j b) (c b)) ≠ 0 := by
  obtain ⟨a, ha⟩ := hne
  exact injective_monomial_sum_ne_zero s j c
    (exponent_injective_on_diagonal s j u hweight) ⟨a, ha, hcoeff a ha⟩

/-- A finite nonzero family has a nonzero lowest-weight polynomial.

The construction also records the inequality needed to make every exponent of
` s ` in the divided family nonnegative. This is finite algebra only.
-/
theorem exists_lowest_weight_polynomial {R : Type*} [Semiring R]
    (s : Finset ℕ) (j : ℕ → ℕ) (c : ℕ → R)
    (hne : s.Nonempty) (hcoeff : ∀ a ∈ s, c a ≠ 0) :
    ∃ u : ℕ,
      (∀ a ∈ s, u ≤ a + j a) ∧
      (s.filter (fun a => a + j a = u)).Nonempty ∧
      (∑ b ∈ s.filter (fun a => a + j a = u),
        Polynomial.monomial (j b) (c b)) ≠ 0 := by
  obtain ⟨a, ha, hmin⟩ := s.exists_min_image (fun b => b + j b) hne
  let u := a + j a
  have hselected : (s.filter (fun b => b + j b = u)).Nonempty :=
    ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
  refine ⟨u, hmin, hselected, ?_⟩
  apply diagonal_monomial_sum_ne_zero _ j c u
  · intro b hb
    exact (Finset.mem_filter.mp hb).2
  · exact hselected
  · intro b hb
    exact hcoeff b (Finset.mem_filter.mp hb).1

end Nagata.W18

end

section

/-!
# Removing the maximal common parameter power

For an actual polynomial coefficient vector, extract a common power of `X`
until its specialization at zero is nonzero. Kernel equations are preserved
by cancellation in the polynomial domain. This is the normalization step
before the manuscript writes `S(s)=Σ s^α S_α` with `S₀≠0`.
-/

noncomputable section

namespace Nagata.W18

/-- A nonzero polynomial vector has a least parameter degree occurring in any
coordinate, even when the index type is not assumed finite. -/
theorem normalize_parameter_vector {K ι : Type*} [Field K]
    (p : ι → Polynomial K) (hp : p ≠ 0) :
    ∃ n : ℕ, ∃ q : ι → Polynomial K,
      (∀ i, p i = Polynomial.X ^ n * q i) ∧
      ∃ i, (q i).coeff 0 ≠ 0 := by
  classical
  have hex : ∃ n : ℕ, ∃ i, (p i).coeff n ≠ 0 := by
    by_contra h
    apply hp
    funext i
    apply Polynomial.ext
    intro n
    have hn : (p i).coeff n = 0 := by
      by_contra hn
      exact h ⟨n, i, hn⟩
    simpa only [Pi.zero_apply, Polynomial.coeff_zero] using hn
  let n := Nat.find hex
  have hsmall : ∀ k < n, ∀ i, (p i).coeff k = 0 := by
    intro k hk i
    by_contra hki
    exact (Nat.find_min hex hk) ⟨i, hki⟩
  have hdiv : ∀ i, Polynomial.X ^ n ∣ p i := by
    intro i
    exact Polynomial.X_pow_dvd_iff.mpr (fun k hk => hsmall k hk i)
  choose q hq using hdiv
  refine ⟨n, q, hq, ?_⟩
  obtain ⟨i, hi⟩ := Nat.find_spec hex
  refine ⟨i, ?_⟩
  intro hzero
  obtain ⟨r, hr⟩ := Polynomial.X_dvd_iff.mpr hzero
  have hdivsucc : Polynomial.X ^ (n + 1) ∣ p i := by
    refine ⟨r, ?_⟩
    rw [hq i, hr, pow_succ, mul_assoc]
  exact hi (Polynomial.X_pow_dvd_iff.mp hdivsucc n (Nat.lt_succ_self n))

/-- Removing a common parameter power preserves every polynomial matrix kernel
equation and leaves a vector whose value at zero is nonzero. -/
theorem normalize_parameter_kernel {K ι κ : Type*} [Field K] [Fintype ι]
    (A : Matrix κ ι (Polynomial K)) (p : ι → Polynomial K)
    (hp : p ≠ 0) (hAp : A.mulVec p = 0) :
    ∃ n : ℕ, ∃ q : ι → Polynomial K,
      (∀ i, p i = Polynomial.X ^ n * q i) ∧
      (∃ i, (q i).coeff 0 ≠ 0) ∧ A.mulVec q = 0 := by
  obtain ⟨n, q, hq, hqzero⟩ := normalize_parameter_vector p hp
  refine ⟨n, q, hq, hqzero, ?_⟩
  have hpeq : p = (Polynomial.X : Polynomial K) ^ n • q := by
    funext i
    exact hq i
  rw [hpeq, Matrix.mulVec_smul] at hAp
  funext k
  exact (mul_eq_zero.mp (congrFun hAp k)).resolve_left
    (pow_ne_zero n Polynomial.X_ne_zero)

end Nagata.W18

end
end

section

/-!
# A polynomial kernel from kernels at general parameter values
-/

noncomputable section
open scoped BigOperators

namespace Nagata.W18

/-- A finite family in a fraction field has a common nonzero denominator. -/
theorem clear_finite_denominators {R : Type*} [CommRing R] [IsDomain R]
    {ι : Type*} [Finite ι] (v : ι → FractionRing R) :
    ∃ d : R, d ≠ 0 ∧ ∃ p : ι → R,
      ∀ i, algebraMap R (FractionRing R) (p i) =
        algebraMap R (FractionRing R) d * v i := by
  classical
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors R) v
  choose p hp using hd
  refine ⟨d, nonZeroDivisors.coe_ne_zero d, p, ?_⟩
  intro i
  simpa only [Algebra.smul_def] using hp i

/-- Mapping a scalar identity matrix maps only its scalar. -/
theorem map_scalar_identity {R K : Type*} [CommRing R] [CommRing K]
    {ι : Type*} [DecidableEq ι] (f : R →+* K) (d : R) :
    (d • (1 : Matrix ι ι R)).map f = f d • (1 : Matrix ι ι K) := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.map_apply, h, smul_eq_mul]

/-- An injective fraction-field matrix has a polynomial left inverse up to a
single nonzero scalar. This is an actual denominator-cleared identity. -/
theorem polynomial_scaled_left_inverse {R : Type*} [CommRing R] [IsDomain R]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix κ ι R)
    (hinj : Function.Injective (A.map (algebraMap R (FractionRing R))).mulVec) :
    ∃ d : R, d ≠ 0 ∧ ∃ D : Matrix ι κ R, D * A = d • (1 : Matrix ι ι R) := by
  classical
  let f := algebraMap R (FractionRing R)
  obtain ⟨g, hg⟩ := (Matrix.toLin' (A.map f)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  let C := LinearMap.toMatrix' g
  have hC : C * A.map f = 1 := by
    simpa only [C, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin',
      LinearMap.toMatrix'_id] using congrArg LinearMap.toMatrix' hg
  obtain ⟨d, hd, p, hp⟩ := clear_finite_denominators (fun z : ι × κ => C z.1 z.2)
  let D : Matrix ι κ R := fun i k => p (i, k)
  have hD : D.map f = f d • C := by
    ext i k
    exact hp (i, k)
  refine ⟨d, hd, D, ?_⟩
  apply Matrix.map_injective (IsFractionRing.injective R (FractionRing R))
  change (D * A).map f = (d • (1 : Matrix ι ι R)).map f
  rw [Matrix.map_mul, hD, Matrix.smul_mul, hC, map_scalar_identity]

/-- Clearing a nonzero fraction-field kernel preserves nonzeroness and
produces an actual kernel vector over the original domain. -/
theorem clear_fraction_kernel {R : Type*} [CommRing R] [IsDomain R]
    {ι κ : Type*} [Fintype ι] (A : Matrix κ ι R)
    (v : ι → FractionRing R) (hv : v ≠ 0)
    (hAv : (A.map (algebraMap R (FractionRing R))).mulVec v = 0) :
    ∃ p : ι → R, p ≠ 0 ∧ A.mulVec p = 0 := by
  classical
  let f := algebraMap R (FractionRing R)
  obtain ⟨d, hd, p, hp⟩ := clear_finite_denominators v
  have hfd : f d ≠ 0 := by
    intro hz
    exact hd (IsFractionRing.injective R (FractionRing R) (by simpa [f] using hz))
  have hmap : f ∘ p = f d • v := by
    funext i
    exact hp i
  refine ⟨p, ?_, ?_⟩
  · intro hpzero
    apply hv
    funext i
    have hi : f d * v i = 0 := by
      rw [← hp i, hpzero]
      exact map_zero f
    exact (mul_eq_zero.mp hi).resolve_left hfd
  · funext k
    apply IsFractionRing.injective R (FractionRing R)
    change f ((A.mulVec p) k) = f 0
    rw [RingHom.map_mulVec, hmap, Matrix.mulVec_smul, hAv]
    simp

/-- Polynomial kernel identities specialize at every parameter value. -/
theorem specialize_polynomial_kernel {K ι κ : Type*} [Field K] [Fintype ι]
    (A : Matrix κ ι (Polynomial K)) (p : ι → Polynomial K)
    (hp : A.mulVec p = 0) (s : K) :
    (A.map (Polynomial.evalRingHom s)).mulVec (fun i => (p i).eval s) = 0 := by
  funext k
  have h := RingHom.map_mulVec (Polynomial.evalRingHom s) A p k
  rw [hp] at h
  simpa only [Pi.zero_apply, map_zero, Polynomial.coe_evalRingHom,
    Function.comp_def] using h.symm

/-- A polynomial nonzero scalar cannot vanish at every parameter outside a
finite exceptional set. -/
theorem exists_parameter_avoiding_roots {K : Type*} [Field K] [Infinite K]
    (E : Finset K) (d : Polynomial K) (hd : d ≠ 0) :
    ∃ s : K, s ∉ E ∧ d.eval s ≠ 0 := by
  obtain ⟨s, hs⟩ := (E.finite_toSet.union (Polynomial.finite_setOfPred_isRoot hd)).exists_notMem
  exact ⟨s, fun h => hs (Or.inl h), fun h => hs (Or.inr h)⟩

/-- General specialized kernels force a kernel over the rational function field. -/
theorem rational_kernel_of_general_specialized_kernel
    {K : Type*} [Field K] [Infinite K]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix κ ι (Polynomial K)) (E : Finset K)
    (hkernel : ∀ s ∉ E, ∃ v : ι → K, v ≠ 0 ∧
      (A.map (Polynomial.evalRingHom s)).mulVec v = 0) :
    ∃ v : ι → FractionRing (Polynomial K), v ≠ 0 ∧
      (A.map (algebraMap (Polynomial K) (FractionRing (Polynomial K)))).mulVec v = 0 := by
  classical
  by_contra hnone
  have hinj : Function.Injective
      (A.map (algebraMap (Polynomial K) (FractionRing (Polynomial K)))).mulVec := by
    have hker : LinearMap.ker
        (Matrix.mulVecLin (A.map (algebraMap (Polynomial K)
          (FractionRing (Polynomial K))))) = ⊥ := by
      apply Matrix.ker_mulVecLin_eq_bot_iff.mpr
      intro v hv
      by_contra hne
      exact hnone ⟨v, hne, hv⟩
    exact LinearMap.ker_eq_bot.mp hker
  obtain ⟨d, hd, D, hDA⟩ := polynomial_scaled_left_inverse A hinj
  obtain ⟨s, hsE, hds⟩ := exists_parameter_avoiding_roots E d hd
  obtain ⟨v, hv, hAv⟩ := hkernel s hsE
  let ev := Polynomial.evalRingHom s
  have hDAeval : D.map ev * A.map ev = d.eval s • (1 : Matrix ι ι K) := by
    have h := congrArg (fun M : Matrix ι ι (Polynomial K) => M.map ev) hDA
    change (D * A).map ev = (d • (1 : Matrix ι ι (Polynomial K))).map ev at h
    rw [Matrix.map_mul (f := ev), map_scalar_identity] at h
    exact h
  have hscalar : d.eval s • v = 0 := by
    calc
      d.eval s • v = (d.eval s • (1 : Matrix ι ι K)).mulVec v := by
        rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (D.map ev * A.map ev).mulVec v := by rw [hDAeval]
      _ = (D.map ev).mulVec ((A.map ev).mulVec v) :=
        (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hAv, Matrix.mulVec_zero]
  apply hv
  funext i
  exact (mul_eq_zero.mp (congrFun hscalar i)).resolve_left hds

/-- The complete algebraic family step: kernels at all general parameters
supply a nonzero polynomial family of coefficient vectors in the kernel. -/
theorem polynomial_kernel_of_general_specialized_kernel
    {K : Type*} [Field K] [Infinite K]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix κ ι (Polynomial K)) (E : Finset K)
    (hkernel : ∀ s ∉ E, ∃ v : ι → K, v ≠ 0 ∧
      (A.map (Polynomial.evalRingHom s)).mulVec v = 0) :
    ∃ p : ι → Polynomial K, p ≠ 0 ∧ A.mulVec p = 0 := by
  obtain ⟨v, hv, hAv⟩ := rational_kernel_of_general_specialized_kernel A E hkernel
  exact clear_fraction_kernel A v hv hAv

end Nagata.W18

end
end

section

namespace Nagata.W18

/-- The manuscript's algebraic family conclusion, including nonzero constant
coefficient, follows from nonzero kernels at all general parameters. -/
theorem normalized_kernel_of_general_specialized_kernel
    {K : Type*} [Field K] [Infinite K]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix κ ι (Polynomial K)) (E : Finset K)
    (hkernel : ∀ s ∉ E, ∃ v : ι → K, v ≠ 0 ∧
      (A.map (Polynomial.evalRingHom s)).mulVec v = 0) :
    ∃ q : ι → Polynomial K, (∃ i, (q i).coeff 0 ≠ 0) ∧ A.mulVec q = 0 := by
  obtain ⟨p, hp, hAp⟩ := polynomial_kernel_of_general_specialized_kernel A E hkernel
  obtain ⟨n, q, _, hqzero, hAq⟩ := normalize_parameter_kernel A p hp hAp
  exact ⟨q, hqzero, hAq⟩

end Nagata.W18

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_Configuration
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
attribute [-simp] _root_.OAI.Nagata.W06.TorusConfiguration.embeddedConfiguration_apply _root_.OAI.Nagata.W06.TorusConfiguration.reindexConfiguration_apply _root_.OAI.Nagata.W16.AssociatedBundle.base_mk _root_.OAI.Nagata.W16.AssociatedBundle.base_vectorOfBase _root_.OAI.Nagata.W16.AssociatedBundle.fiberCoordinate_vectorOfBase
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

/-- Normalized affine coordinates do not depend on the representative chosen
by `Projectivization.rep`. -/
theorem chartCoordinates_mk (c : Fin 3) (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    chartCoordinates c (Projectivization.mk ℂ v hv) =
      fun j : ChartVariables c => v j.val / v c := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  funext j
  simp only [chartCoordinates, ← ha, Pi.smul_apply, Units.smul_def, smul_eq_mul]
  exact mul_div_mul_left _ _ a.ne_zero

theorem mk_rep_coordinate_ne_zero_iff (v : Fin 3 → ℂ) (hv : v ≠ 0) (c : Fin 3) :
    (Projectivization.mk ℂ v hv).rep c ≠ 0 ↔ v c ≠ 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  rw [← ha]
  simp [Units.smul_def, smul_eq_mul, a.ne_zero]

theorem dehomogenize_pow (c : Fin 3) (F : MvPolynomial (Fin 3) ℂ) (N : ℕ) :
    dehomogenize c (F ^ N) = dehomogenize c F ^ N := by
  exact MvPolynomial.eval₂_pow _ _

theorem multiplicityAtLeast_pow {F : MvPolynomial (Fin 3) ℂ}
    {p : PlanePoint} {m : ℕ} (hF : multiplicityAtLeast F p m) (N : ℕ) :
    multiplicityAtLeast (F ^ N) p (m * N) := by
  intro c hc
  rw [dehomogenize_pow]
  exact AffineMultiplicity.orderAtLeast_pow (hF c hc) N

end Nagata.ProjectiveGeometry

end
end

section

/-! # Explicit two-coordinate charts on products of projective planes -/

noncomputable section

namespace Nagata.ProjectiveGeometry

/-- Identification with the direct two-variable chart substitution used by
the global homogeneous coefficient matrix. -/
theorem chartDehomogenize₂_eq_eval₂_insertNth (c : Fin 3)
    (F : MvPolynomial (Fin 3) ℂ) :
    chartDehomogenize₂ c F =
      MvPolynomial.eval₂ MvPolynomial.C (c.insertNth 1 MvPolynomial.X) F := by
  let e : MvPolynomial (Fin 3) ℂ →+* MvPolynomial (Fin 2) ℂ :=
    (MvPolynomial.rename (chartIndexEquiv c).symm).toRingHom.comp
      (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun j => if h : j = c then 1 else MvPolynomial.X ⟨j, h⟩))
  have he : e = MvPolynomial.eval₂Hom MvPolynomial.C (c.insertNth 1 MvPolynomial.X) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [e]
    · intro j
      by_cases hj : j = c
      · subst j
        simp [e]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        simp [e]
  exact RingHom.congr_fun he F

theorem orderAtLeast_chartDehomogenize₂_iff (c : Fin 3) (p : PlanePoint)
    (F : MvPolynomial (Fin 3) ℂ) (m : ℕ) :
    AffineMultiplicity.orderAtLeast (chartCoordinates₂ c p) m (chartDehomogenize₂ c F) ↔
      AffineMultiplicity.orderAtLeast (chartCoordinates c p) m (dehomogenize c F) := by
  let e := (MvPolynomial.renameEquiv ℂ (chartIndexEquiv c).symm).toRingEquiv
  have he : ∀ f, MvPolynomial.eval (chartCoordinates₂ c p) (e f) =
      MvPolynomial.eval (chartCoordinates c p) f := by
    intro f
    change MvPolynomial.eval (chartCoordinates₂ c p)
      (MvPolynomial.rename (chartIndexEquiv c).symm f) = _
    rw [MvPolynomial.eval_rename]
    have hcoords : chartCoordinates₂ c p ∘ (chartIndexEquiv c).symm =
        chartCoordinates c p := by
      funext j
      simp [chartCoordinates₂]
    rw [hcoords]
  exact AffineMultiplicity.orderAtLeast_equiv_iff
    (chartCoordinates c p) (chartCoordinates₂ c p) e he m (dehomogenize c F)

theorem chartPoint₂_coordinate_ne_zero (c : Fin 3) (z : Fin 2 → ℂ) :
    (chartPoint₂ c z).rep c ≠ 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ
    (chartVector₂ c z) (chartVector₂_ne_zero c z)
  have hcoord : (chartPoint₂ c z).rep c = (a : ℂ) := by
    change (Projectivization.mk ℂ (chartVector₂ c z) (chartVector₂_ne_zero c z)).rep c = _
    rw [← ha]
    simp [chartVector₂, Units.smul_def]
  rw [hcoord]
  exact a.ne_zero

theorem chartCoordinates₂_chartPoint₂ (c : Fin 3) (z : Fin 2 → ℂ) :
    chartCoordinates₂ c (chartPoint₂ c z) = z := by
  funext j
  change chartCoordinates c (Projectivization.mk ℂ (chartVector₂ c z)
    (chartVector₂_ne_zero c z)) (chartIndexEquiv c j) = z j
  rw [chartCoordinates_mk]
  simp [chartVector₂]

theorem chartPoint₂_chartCoordinates₂ (c : Fin 3) (p : PlanePoint)
    (hc : p.rep c ≠ 0) : chartPoint₂ c (chartCoordinates₂ c p) = p := by
  apply Eq.trans ?_ (Projectivization.mk_rep p)
  apply (Projectivization.mk_eq_mk_iff' ℂ
    (chartVector₂ c (chartCoordinates₂ c p)) p.rep
    (chartVector₂_ne_zero c (chartCoordinates₂ c p)) p.rep_nonzero).mpr
  refine ⟨(p.rep c)⁻¹, ?_⟩
  funext j
  by_cases hj : j = c
  · subst j
    simp [chartVector₂, hc]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simp [chartVector₂, chartCoordinates₂, chartCoordinates, div_eq_mul_inv, mul_comm]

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

/-! Binary homogeneous equations on `[U:Z]`, restricted to `Z=1`. -/

noncomputable section

namespace Nagata.W16

open scoped BigOperators

theorem binaryAffine_eq_sum (F : MvPolynomial (Fin 2) ℂ) :
    binaryAffine F = ∑ u ∈ F.support, Polynomial.C (F.coeff u) * Polynomial.X ^ u 0 := by
  classical
  rw [binaryAffine, MvPolynomial.eval₂_eq']
  apply Finset.sum_congr rfl
  intro u _
  simp

theorem binaryAffine_eval (F : MvPolynomial (Fin 2) ℂ) (z : ℂ) :
    (binaryAffine F).eval z = MvPolynomial.eval (fun i : Fin 2 => if i = 0 then z else 1) F := by
  classical
  simp [binaryAffine_eq_sum, MvPolynomial.eval_eq', Polynomial.eval_finsetSum]

theorem binaryAffine_normalized {F : MvPolynomial (Fin 2) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) (x : Fin 2 → ℂ) (hc : x 1 ≠ 0) :
    (binaryAffine F).eval (x 0 / x 1) = (x 1)⁻¹ ^ d * MvPolynomial.eval x F := by
  rw [binaryAffine_eval]
  have hcoords : (fun i : Fin 2 => if i = 0 then x 0 / x 1 else 1) =
      fun i => (x 1)⁻¹ * x i := by
    funext i
    fin_cases i <;> simp [hc, div_eq_mul_inv, mul_comm]
  rw [hcoords]
  exact homogeneous_eval_scale hF x (x 1)⁻¹

theorem binaryAffine_eq_zero_imp {F : MvPolynomial (Fin 2) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) (hf : binaryAffine F = 0) : F = 0 := by
  have hmul : MvPolynomial.X 1 * F = 0 := by
    apply ((MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2)).mul hF).eq_zero_of_forall_eval_eq_zero
    intro x
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_X]
    by_cases hc : x 1 = 0
    · simp [hc]
    · have hval := binaryAffine_normalized hF x hc
      rw [hf, Polynomial.eval_zero] at hval
      have hz : MvPolynomial.eval x F = 0 :=
        (mul_eq_zero.mp hval.symm).resolve_left (pow_ne_zero d (inv_ne_zero hc))
      rw [hz, mul_zero]
  exact (mul_eq_zero.mp hmul).resolve_left (MvPolynomial.X_ne_zero 1)

theorem binaryAffine_ne_zero {F : MvPolynomial (Fin 2) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) (hf : F ≠ 0) : binaryAffine F ≠ 0 := by
  intro hz
  exact hf (binaryAffine_eq_zero_imp hF hz)

theorem binaryAffine_natDegree_le {F : MvPolynomial (Fin 2) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) : (binaryAffine F).natDegree ≤ d := by
  classical
  rw [binaryAffine_eq_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro u hu
  apply (Polynomial.natDegree_C_mul_X_pow_le (F.coeff u) (u 0)).trans
  rw [hF.degree_eq_sum_deg_support hu]
  by_cases hz : u 0 = 0
  · simp [hz]
  · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hz)

end Nagata.W16

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_AnalyticOrder
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Analytic coefficient order, nested order, and ideal-power multiplicity
-/

section

noncomputable section
namespace Nagata.W18
open Nagata.CoefficientSpaces

/-- Exact transverse derivative of an actual polynomial of function coefficients.
No analyticity assumption on the coefficient functions is needed for this identity. -/
theorem scalarExpression_iteratedDeriv_zero
    (F : Polynomial (ℂ → ℂ)) (j : ℕ) (z : ℂ) :
    iteratedDeriv j (fun w => scalarExpression F z w) 0 =
      (j.factorial : ℂ) * F.coeff j z := by
  classical
  simp only [scalarExpression, Polynomial.sum_def]
  rw [iteratedDeriv_fun_sum (fun k _ =>
    contDiffAt_const.mul (contDiffAt_id.pow k))]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  rw [Finset.sum_eq_single j]
  · simp [mul_comm]
  · intro k hk hkj
    simp [Ne.symm hkj]
  · intro hj
    have hc : F.coeff j = 0 := by
      simpa only [Polynomial.mem_support_iff, not_not] using hj
    simp [hc]

/-- Nonzero constant multiplication preserves analytic order of an analytic germ. -/
theorem analyticOrderAt_nonzero_const_mul
    (f : ℂ → ℂ) (a c : ℂ) (hc : c ≠ 0) (hf : AnalyticAt ℂ f a) :
    analyticOrderAt (fun z => c * f z) a = analyticOrderAt f a := by
  have hconst : AnalyticAt ℂ (fun _ : ℂ => c) a := analyticAt_const
  change analyticOrderAt ((fun _ : ℂ => c) * f) a = _
  rw [analyticOrderAt_mul hconst hf, hconst.analyticOrderAt_eq_zero.mpr hc, zero_add]

/-- Joint analyticity forces analyticity of every actual function coefficient,
including indices above the polynomial degree. -/
theorem scalar_coefficient_analyticAt
    (F : Polynomial (ℂ → ℂ)) (a : ℂ) (j : ℕ)
    (hF : AnalyticAt ℂ (fun p : ℂ × ℂ => scalarExpression F p.1 p.2) (a, 0)) :
    AnalyticAt ℂ (F.coeff j) a := by
  have hd := Nagata.W19.analyticAt_transverse_iteratedDeriv a hF j
  have he : (fun x => iteratedDeriv j (fun y => scalarExpression F x y) 0) =
      (fun x => (j.factorial : ℂ) * F.coeff j x) := by
    funext x
    exact scalarExpression_iteratedDeriv_zero F j x
  rw [he] at hd
  have hc : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hh := (analyticAt_const (v := (j.factorial : ℂ)⁻¹)).mul hd
  change AnalyticAt ℂ (fun x => (j.factorial : ℂ)⁻¹ *
    ((j.factorial : ℂ) * F.coeff j x)) a at hh
  simpa only [← mul_assoc, inv_mul_cancel₀ hc, one_mul] using hh

/-- Ordinary analytic order at a zero-displacement point gives order `m-j`
of every genuine scalar coefficient, with natural truncated subtraction. -/
theorem scalar_coefficient_order
    (F : Polynomial (ℂ → ℂ)) (a : ℂ) (m j : ℕ)
    (hF : Nagata.Workers.W28.HasAnalyticOrderAtLeast (𝕜 := ℂ)
      (fun p : ℂ × ℂ => scalarExpression F p.1 p.2) (a, 0) m) :
    ((m - j : ℕ) : ℕ∞) ≤ analyticOrderAt (F.coeff j) a := by
  obtain ⟨P, hP, hzero⟩ := hF
  have ho := Nagata.W19.transverse_iteratedDeriv_order_of_powerSeries a hP m j hzero
  have he : (fun x => iteratedDeriv j (fun y => scalarExpression F x y) 0) =
      (fun x => (j.factorial : ℂ) * F.coeff j x) := by
    funext x
    exact scalarExpression_iteratedDeriv_zero F j x
  rw [he] at ho
  rw [analyticOrderAt_nonzero_const_mul (F.coeff j) a (j.factorial : ℂ)
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
    (scalar_coefficient_analyticAt F a j ⟨P, hP⟩)] at ho
  exact ho

end Nagata.W18

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_AssociatedBundles
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Associated line bundles of multiplier actions
-/

section

/-!
# Actual associated bundles over a homogeneous plane curve

For a homogeneous equation `G`, the weight-`k` bundle is the quotient of
pairs `(x,w)` with `x ≠ 0` and `G(x)=0` by
`(x,w) ~ (λx, λ^k w)`, `λ ∈ ℂˣ`. Its base is the actual projectivization.
The quotient and its chart maps contain no section-existence, dimension,
normal-bundle, or degeneration assumptions.
-/

noncomputable section

namespace Nagata.W16.AssociatedBundle

open Nagata.ProjectiveGeometry

variable {n : ℕ} (G : NonzeroHomogeneousForm n)

variable {G}

open scoped BigOperators

theorem weightedEval_scale (s : Finset ℕ) (T : ℕ → PlanePolynomial) (j : ℕ → ℕ)
    (d k : ℕ) (hdeg : ∀ a ∈ s, (T a).IsHomogeneous (d - k * j a))
    (hkj : ∀ a ∈ s, k * j a ≤ d) (x : Fin 3 → ℂ) (w u : ℂ) :
    weightedEval s T j (u • x) (u ^ k * w) = u ^ d * weightedEval s T j x w := by
  unfold weightedEval
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  change MvPolynomial.eval (fun i => u * x i) (T a) * (u ^ k * w) ^ j a = _
  rw [homogeneous_eval_scale (hdeg a ha), mul_pow, ← pow_mul]
  calc
    (u ^ (d - k * j a) * MvPolynomial.eval x (T a)) *
        (u ^ (k * j a) * w ^ j a) =
      (u ^ (d - k * j a) * u ^ (k * j a)) *
        (MvPolynomial.eval x (T a) * w ^ j a) := by ac_rfl
    _ = u ^ d * (MvPolynomial.eval x (T a) * w ^ j a) := by
      rw [← pow_add, Nat.sub_add_cancel (hkj a ha)]

end Nagata.W16.AssociatedBundle

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_LineObstructions
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Restriction and obstruction along projective lines
-/

section

noncomputable section
namespace Nagata.W04.Dimension
open MvPolynomial

variable (K : Type*) [Field K] (n : ℕ)

theorem lastVariableEquiv_symm_C (p : MvPolynomial (Fin n) K) :
    (lastVariableEquiv K n).symm (Polynomial.C p) =
      MvPolynomial.rename Fin.castSucc p := by
  have h : (lastVariableEquiv K n).symm.toAlgHom.comp Polynomial.CAlgHom =
      MvPolynomial.rename (R := K) Fin.castSucc := by
    ext i
    simp [lastVariableEquiv, MvPolynomial.optionEquivLeft_symm_C_X]
  exact DFunLike.congr_fun h p

variable {K n}

theorem height_le_one_of_independent_quotient
    (I : Ideal (MvPolynomial (Fin (n + 1)) K)) [I.IsPrime]
    (hind : AlgebraicIndependent K
      (fun i : Fin n => Ideal.Quotient.mk I (MvPolynomial.X i.castSucc))) :
    I.height ≤ 1 := by
  let e := lastVariableEquiv K n
  let J := I.comap e.symm.toRingEquiv.toRingHom
  have : J.IsPrime := Ideal.comap_isPrime _ I
  have hmap : (Ideal.Quotient.mkₐ K I).comp
      (MvPolynomial.rename Fin.castSucc) =
      MvPolynomial.aeval (fun i : Fin n => Ideal.Quotient.mk I
        (MvPolynomial.X i.castSucc)) := by
    ext i
    simp
  have hC : J.comap Polynomial.C = ⊥ := by
    apply bot_unique
    intro p hp
    have hzero : Ideal.Quotient.mk I (MvPolynomial.rename Fin.castSucc p) = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      change e.symm (Polynomial.C p) ∈ I at hp
      simpa [e, lastVariableEquiv_symm_C] using hp
    have hp0 : p = 0 := hind (by
      rw [← hmap]
      simpa using hzero)
    simpa using hp0
  have hheight : J.height = I.height := e.symm.toRingEquiv.height_comap I
  rw [← hheight]
  exact polynomial_height_le_one J hC

end Nagata.W04.Dimension

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_BinaryForms
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Binary homogeneous factorization and prime line equations
-/

section

/-! The exact dimension of degree-k ternary homogeneous forms, for the square
case's evaluation-map dimension argument. All objects are the actual mathlib
MvPolynomial homogeneous submodules. -/
noncomputable section
namespace Nagata.W02

/-- Stars and bars for three variables, with the exact binomial convention
required by the manuscript. -/
theorem card_degreeExponent (k : ℕ) :
    Fintype.card (DegreeExponent k) = (k + 2).choose 2 := by
  rw [Fintype.card_congr (degreeExponentEquiv k), Fintype.card_coe,
    Finset.card_finsuppAntidiag_nat_eq_choose]
  simp only [Finset.card_univ, Fintype.card_fin]
  have he : 3 + k - 1 = k + 2 := by omega
  rw [he]
  exact Nat.choose_symm_add

end Nagata.W02

end
end

section

noncomputable section
namespace Nagata.W02
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- Decoding a homogeneous coefficient vector and evaluating is exactly its
linear combination of evaluated monomials. -/
theorem aeval_homogeneousCoefficientEquiv_symm (d : ℕ) (s : Fin 3 → A)
    (c : DegreeExponent d →₀ K) :
    MvPolynomial.aeval s
      (((homogeneousCoefficientEquiv K d).symm c) : MvPolynomial (Fin 3) K) =
    Finsupp.linearCombination K
      (fun e : DegreeExponent d => MvPolynomial.aeval s (MvPolynomial.monomial e.val (1 : K))) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => simp only [map_add, Submodule.coe_add, hc, hc']
  | single e a =>
    rw [homogeneousCoefficientEquiv_symm_single, Finsupp.linearCombination_single]
    simp [MvPolynomial.aeval_monomial, Algebra.smul_def]

end Nagata.W02

end
end

section

/-! Actual splitting of binary homogeneous complex polynomials. The coordinate
factor at infinity is retained with exponent d−natDegree(dehomogenization). -/
noncomputable section
namespace Nagata.W02
open MvPolynomial

theorem binaryLinear_homogeneous (r : ℂ) : (binaryLinear r).IsHomogeneous 1 := by
  exact (isHomogeneous_X ℂ (0 : Fin 2)).sub ((isHomogeneous_X ℂ (1 : Fin 2)).C_mul r)

theorem binaryRootProduct_homogeneous (s : Multiset ℂ) :
    (binaryRootProduct s).IsHomogeneous s.card := by
  induction s using Multiset.induction_on with
  | empty => simpa [binaryRootProduct] using (isHomogeneous_one (Fin 2) ℂ)
  | @cons r s ih =>
    simpa [binaryRootProduct, Nat.add_comm] using (binaryLinear_homogeneous r).mul ih

/-- Exact projective factorization, including constant forms and all roots at
infinity. Every displayed factor is a nonzero homogeneous linear form. -/
theorem binary_homogeneous_factorization {F : BinaryForm} {d : ℕ}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0) :
    ∃ (c : ℂ) (e : ℕ) (s : Multiset ℂ), c ≠ 0 ∧ e + s.card = d ∧
      F = C c * ((X 1 : BinaryForm) ^ e * binaryRootProduct s) := by
  let q := Nagata.W16.binaryAffine F
  have hq : q ≠ 0 := Nagata.W16.binaryAffine_ne_zero hF hF0
  have hqd : q.natDegree ≤ d := Nagata.W16.binaryAffine_natDegree_le hF
  have hroots : q.roots.card = q.natDegree := (IsAlgClosed.splits q).natDegree_eq_card_roots.symm
  let G : BinaryForm := C q.leadingCoeff * (X 1 ^ (d - q.natDegree) * binaryRootProduct q.roots)
  have hG : G.IsHomogeneous d := by
    have hp := ((isHomogeneous_X ℂ (1 : Fin 2)).pow (d - q.natDegree)).mul
      (binaryRootProduct_homogeneous q.roots)
    have hh := hp.C_mul q.leadingCoeff
    simpa only [one_mul, hroots, Nat.sub_add_cancel hqd] using hh
  have heval : binaryAffineHom G = q := by
    change binaryAffineHom (C q.leadingCoeff * (X 1 ^ (d - q.natDegree) * binaryRootProduct q.roots)) = q
    rw [map_mul, map_mul, map_pow, binaryAffineHom_rootProduct]
    have hC : binaryAffineHom (C q.leadingCoeff) = Polynomial.C q.leadingCoeff := by
      simp [binaryAffineHom]
    have hX : binaryAffineHom (X 1) = (1 : Polynomial ℂ) := by simp [binaryAffineHom]
    rw [hC, hX, one_pow, one_mul]
    exact (IsAlgClosed.splits q).eq_prod_roots.symm
  have hzero : Nagata.W16.binaryAffine (F - G) = 0 := by
    change binaryAffineHom (F - G) = 0
    rw [map_sub, heval]
    change q - q = 0
    exact sub_self q
  have heq : F = G := sub_eq_zero.mp (Nagata.W16.binaryAffine_eq_zero_imp (hF.sub hG) hzero)
  exact ⟨q.leadingCoeff, d - q.natDegree, q.roots, Polynomial.leadingCoeff_ne_zero.mpr hq,
    by omega, heq⟩

end Nagata.W02

end
end

section

noncomputable section
namespace Nagata.W02
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

/-- A homogeneous binary relation in a prime ideal forces a linear relation. -/
theorem binary_homogeneous_notMem {J : Ideal BinaryForm} (hJ : J.IsPrime)
    (hlin : ∀ a b : ℂ, C a * X 0 + C b * X 1 ∈ J → a = 0 ∧ b = 0)
    {F : BinaryForm} {d : ℕ} (hF : F.IsHomogeneous d) (hF0 : F ≠ 0) : F ∉ J := by
  let := hJ
  have hX : (X 1 : BinaryForm) ∉ J := by
    intro h
    have := (hlin 0 1 (by simpa using h)).2
    exact one_ne_zero this
  have hL (r : ℂ) : binaryLinear r ∉ J := by
    intro h
    have := (hlin 1 (-r) (by simpa [binaryLinear, sub_eq_add_neg] using h)).1
    exact one_ne_zero this
  have hpow (e : ℕ) : (X 1 : BinaryForm) ^ e ∉ J := by
    induction e with
    | zero => simpa using hJ.one_notMem
    | succ e ih => simpa only [pow_succ, hJ.mul_mem_iff_mem_or_mem, not_or] using And.intro ih hX
  have hprod (s : Multiset ℂ) : binaryRootProduct s ∉ J := by
    induction s using Multiset.induction_on with
    | empty => simpa [binaryRootProduct] using hJ.one_notMem
    | @cons r s ih =>
      simpa only [binaryRootProduct, Multiset.map_cons, Multiset.prod_cons,
        hJ.mul_mem_iff_mem_or_mem, not_or] using And.intro (hL r) ih
  obtain ⟨c, e, s, hc, _, heq⟩ := binary_homogeneous_factorization hF hF0
  rw [heq, hJ.mul_mem_iff_mem_or_mem, not_or]
  refine ⟨Ideal.notMem_of_isUnit J ((isUnit_iff_ne_zero.mpr hc).map C), ?_⟩
  rw [hJ.mul_mem_iff_mem_or_mem, not_or]
  exact ⟨hpow e, hprod s⟩

/-- Component closure upgrades the homogeneous conclusion to every binary polynomial. -/
theorem binary_eq_zero_of_mem {J : Ideal BinaryForm} (hJ : J.IsPrime)
    (hcomp : ∀ F ∈ J, ∀ d, homogeneousComponent d F ∈ J)
    (hlin : ∀ a b : ℂ, C a * X 0 + C b * X 1 ∈ J → a = 0 ∧ b = 0)
    {F : BinaryForm} (hF : F ∈ J) : F = 0 := by
  have hz (d : ℕ) : homogeneousComponent d F = 0 := by
    by_contra hn
    exact binary_homogeneous_notMem hJ hlin (homogeneousComponent_isHomogeneous d F) hn
      (hcomp F hF d)
  rw [← sum_homogeneousComponent F]
  simp only [hz, Finset.sum_const_zero]

/-- Renaming preserves each ordinary homogeneous component, including collisions. -/
theorem homogeneousComponent_rename {σ ι : Type*} (e : σ → ι)
    (F : MvPolynomial σ ℂ) (d : ℕ) :
    homogeneousComponent d (rename e F) = rename e (homogeneousComponent d F) := by
  induction F using MvPolynomial.induction_on' with
  | monomial u a =>
    have h := isHomogeneous_monomial a (show u.degree = u.degree from rfl)
    rw [homogeneousComponent_of_mem (h.rename_isHomogeneous (f := e)), homogeneousComponent_of_mem h]
    split_ifs <;> simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]

/-- Concrete ordinary component closure extracted from mathlib's graded ideal. -/
theorem component_mem_of_isHomogeneous {σ : Type*} {I : Ideal (MvPolynomial σ ℂ)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ ℂ)) {P : MvPolynomial σ ℂ}
    (hP : P ∈ I) (n : ℕ) : homogeneousComponent n P ∈ I := by
  have hh := hI n hP
  have hcomp (D : DirectSum.Decomposition (homogeneousSubmodule σ ℂ)) :
      (D.decompose' P n : MvPolynomial σ ℂ) = homogeneousComponent n P := by
    rw [Subsingleton.elim D MvPolynomial.decomposition,
      MvPolynomial.decomposition.decompose'_apply]
  rwa [← DirectSum.Decomposition.decompose'_eq, hcomp] at hh

/-- Two variables in a homogeneous prime quotient have no polynomial relation
if they have no linear relation. This statement uses genuine renamed polynomials. -/
theorem binary_rename_eq_zero_of_mem {σ : Type*} (e : Fin 2 → σ)
    {I : Ideal (MvPolynomial σ ℂ)} (hI : I.IsPrime)
    (hhom : I.IsHomogeneous (homogeneousSubmodule σ ℂ))
    (hlin : ∀ a b : ℂ, C a * X (e 0) + C b * X (e 1) ∈ I → a = 0 ∧ b = 0)
    {F : BinaryForm} (hF : rename e F ∈ I) : F = 0 := by
  let J : Ideal BinaryForm := Ideal.comap (rename e).toRingHom I
  have hJ : J.IsPrime := hI.comap _
  apply binary_eq_zero_of_mem hJ (J := J) ?_ ?_ hF
  · intro P hP d
    change rename e (homogeneousComponent d P) ∈ I
    rw [← homogeneousComponent_rename]
    exact component_mem_of_isHomogeneous hhom hP d
  · intro a b hab
    exact hlin a b (by simpa [J, Ideal.mem_comap] using hab)

/-- Algebraic independence of the two actual coordinate classes in the quotient. -/
theorem algebraicIndependent_quotient_of_no_linear_relation {σ : Type*}
    (e : Fin 2 → σ) {I : Ideal (MvPolynomial σ ℂ)} (hI : I.IsPrime)
    (hhom : I.IsHomogeneous (homogeneousSubmodule σ ℂ))
    (hlin : ∀ a b : ℂ, C a * X (e 0) + C b * X (e 1) ∈ I → a = 0 ∧ b = 0) :
    AlgebraicIndependent ℂ (fun i : Fin 2 => Ideal.Quotient.mk I (X (e i))) := by
  rw [algebraicIndependent_iff]
  intro F hF
  apply binary_rename_eq_zero_of_mem e hI hhom hlin
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have heq : (Ideal.Quotient.mkₐ ℂ I).comp (rename e) =
      aeval (fun i : Fin 2 => Ideal.Quotient.mk I (X (e i))) := by
    ext i
    simp
  exact (congrArg (fun f : BinaryForm →ₐ[ℂ] (MvPolynomial σ ℂ ⧸ I) => f F) heq).trans hF

end Nagata.W02

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_ChartJets
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Affine chart maps, genuine jets, and universal incidence equations
-/

section

noncomputable section

namespace Nagata.W27

open MvPolynomial

attribute [local instance] Classical.decEq

variable {R : Type*} [CommRing R]

theorem homogeneousCoordinates_ne_zero_iff (d : ℕ)
    (F : homogeneousSubmodule (Fin 3) R d) :
    homogeneousCoordinates d F ≠ 0 ↔ F.val ≠ 0 := by
  constructor
  · intro h hz
    apply h
    have hF : F = 0 := Subtype.ext hz
    rw [hF, map_zero]
  · intro h hz
    apply h
    have hF : F = 0 := (homogeneousCoordinates d).injective
      (hz.trans (map_zero (homogeneousCoordinates d)).symm)
    exact congrArg Subtype.val hF

theorem homogeneousCoordinates_symm_ne_zero_iff (d : ℕ)
    (c : HomogeneousMonomial d → R) :
    ((homogeneousCoordinates d).symm c).val ≠ 0 ↔ c ≠ 0 := by
  rw [← homogeneousCoordinates_ne_zero_iff]
  rw [LinearEquiv.apply_symm_apply]

end Nagata.W27

end
end

section

noncomputable section

namespace Nagata.W27

open MvPolynomial

variable {ι R : Type*} [CommRing R]

theorem map_universalTranslate (p : ι × Fin 2 → R) (i : ι)
    (f : MvPolynomial (Fin 2) R) :
    MvPolynomial.map (eval p) (universalTranslate i f) =
      eval₂Hom C (fun j => X j + C (p (i, j))) f := by
  have h : (MvPolynomial.map (eval p)).comp (universalTranslate i) =
      eval₂Hom C (fun j => X j + C (p (i, j))) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [universalTranslate]
    · intro j
      simp [universalTranslate]
  exact RingHom.congr_fun h f

/-- Specializing the polynomial point parameters gives the genuine finite
Taylor coefficient of the translated polynomial. -/
theorem eval_universalJetCoefficient (p : ι × Fin 2 → R) (i : ι)
    (s : Fin 2 →₀ ℕ) (f : MvPolynomial (Fin 2) R) :
    eval p (universalJetCoefficient i s f) =
      (eval₂Hom C (fun j => X j + C (p (i, j))) f).coeff s := by
  rw [universalJetCoefficient, ← coeff_map, map_universalTranslate]

end Nagata.W27

end
end

section

noncomputable section

namespace Nagata.W27

open scoped BigOperators
open MvPolynomial

variable {R : Type*} [CommRing R]

theorem linearMap_eq_sum_basis {κ M : Type*} [Fintype κ] [DecidableEq κ]
    [AddCommMonoid M] [Module R M] (L : (κ → R) →ₗ[R] M) (x : κ → R) :
    L x = ∑ j, x j • L (Pi.single j 1) := by
  classical
  have hx : x = ∑ j, x j • (Pi.single j (1 : R) : κ → R) := by
    funext j
    simp [Pi.single_apply]
  conv_lhs => rw [hx]
  simp only [map_sum, map_smul]

end Nagata.W27

end
end

section

noncomputable section

namespace Nagata.W27

open MvPolynomial

variable {r : ℕ} {R : Type*} [CommRing R]

/-- Finite jet rows exactly express ordinary evaluation-ideal multiplicity
at every point. Different affine polynomials at different chart locations
are allowed here; the projective application uses charts of one global form. -/
theorem all_orders_iff_universal_jets (p : Fin r × Fin 2 → R)
    (m : Fin r → ℕ) (f : Fin r → MvPolynomial (Fin 2) R) :
    (∀ i, Nagata.AffineMultiplicity.orderAtLeast (fun j => p (i, j)) (m i) (f i)) ↔
      ∀ row : PlaneJet r m,
        eval p (universalJetCoefficient row.1 (planeJetExponent row) (f row.1)) = 0 := by
  constructor
  · intro h row
    rw [eval_universalJetCoefficient]
    exact (Nagata.AffineMultiplicity.orderAtLeast_finTwo_iff_taylor_coeff
      _ _ _).mp (h row.1) row.2.val.1.val row.2.val.2.val row.2.property
  · intro h i
    apply (Nagata.AffineMultiplicity.orderAtLeast_finTwo_iff_taylor_coeff _ _ _).mpr
    intro u v huv
    have hu : u < m i := by omega
    have hv : v < m i := by omega
    let row : PlaneJet r m := ⟨i, ⟨(⟨u, hu⟩, ⟨v, hv⟩), huv⟩⟩
    have hr := h row
    rw [eval_universalJetCoefficient] at hr
    exact hr

end Nagata.W27

end
end

section

noncomputable section

namespace Nagata.W27

open scoped BigOperators
open MvPolynomial

attribute [local instance] Classical.decEq

variable {R : Type*} [CommRing R]

variable {r : ℕ}

/-- Specialization of the actual global-basis matrix is exactly the ordinary
Taylor jet of the actual dehomogenized homogeneous polynomial. -/
theorem coefficientEquation_chartPlaneJetMatrix (c : Fin r → Fin 3)
    (d : ℕ) (m : Fin r → ℕ) (p : Fin r × Fin 2 → R)
    (F : homogeneousSubmodule (Fin 3) R d) (row : PlaneJet r m) :
    coefficientEquation (chartPlaneJetMatrix c d m) p (homogeneousCoordinates d F) row =
      eval p (universalJetCoefficient row.1 (planeJetExponent row)
        (directChartHom (c row.1) F.val)) := by
  classical
  have h := linearMap_eq_sum_basis
    ((chartJetPolynomialMap c d m row).comp (homogeneousCoordinates d).symm.toLinearMap)
    (homogeneousCoordinates d F)
  have he := congrArg (eval p) h
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, map_sum, smul_eval,
    chartPlaneJetMatrix, chartJetPolynomialMap, universalJetLinearMap,
    directChartLinearMap, Submodule.coe_subtype, LinearMap.coe_mk,
    AddHom.coe_mk, coefficientEquation, mul_comm] using he.symm

/-- Genuine geometric order conditions in any chosen point charts are exactly
the kernel equations of the actual polynomial matrix. -/
theorem chart_orders_iff_kernel (c : Fin r → Fin 3)
    (d : ℕ) (m : Fin r → ℕ) (p : Fin r × Fin 2 → R)
    (F : homogeneousSubmodule (Fin 3) R d) :
    (∀ i, Nagata.AffineMultiplicity.orderAtLeast (fun j => p (i, j)) (m i)
      (directChartHom (c i) F.val)) ↔
      coefficientLinearMap (chartPlaneJetMatrix c d m) p (homogeneousCoordinates d F) = 0 := by
  rw [all_orders_iff_universal_jets]
  change (∀ row, _) ↔ (fun row => coefficientEquation _ _ _ row) = (fun _ => 0)
  rw [funext_iff]
  exact forall_congr' fun row => by rw [coefficientEquation_chartPlaneJetMatrix]

/-- Both directions retain nonzero actual forms; no curve existence is hidden
in the coordinate-space construction. -/
theorem exists_nonzero_form_iff_chart_kernel (c : Fin r → Fin 3)
    (d : ℕ) (m : Fin r → ℕ) (p : Fin r × Fin 2 → R) :
    (∃ F : homogeneousSubmodule (Fin 3) R d, F.val ≠ 0 ∧
      ∀ i, Nagata.AffineMultiplicity.orderAtLeast (fun j => p (i, j)) (m i)
        (directChartHom (c i) F.val)) ↔
      ∃ v : HomogeneousMonomial d → R, v ≠ 0 ∧
        coefficientLinearMap (chartPlaneJetMatrix c d m) p v = 0 := by
  constructor
  · rintro ⟨F, hF, horder⟩
    exact ⟨homogeneousCoordinates d F,
      (homogeneousCoordinates_ne_zero_iff d F).mpr hF,
      (chart_orders_iff_kernel c d m p F).mp horder⟩
  · rintro ⟨v, hv, hker⟩
    refine ⟨(homogeneousCoordinates d).symm v,
      (homogeneousCoordinates_symm_ne_zero_iff d v).mpr hv, ?_⟩
    apply (chart_orders_iff_kernel c d m p _).mpr
    simpa only [LinearEquiv.apply_symm_apply] using hker

end Nagata.W27

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_Factorization
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Homogeneous factorization and height-one prime generators
-/

section

/-! Height-one prime ideals in a UFD are generated by an actual prime element. -/
namespace Nagata.Workers.W30
open UniqueFactorizationMonoid

variable {R : Type*} [CommRing R] [IsDomain R]

/-- There is no proper inclusion between a nonzero prime and a prime of height at most one. -/
theorem nonzero_prime_eq_of_le_height_one {I P : Ideal R} [I.IsPrime] [P.IsPrime]
    (hI : I ≠ ⊥) (hIP : I ≤ P) (hP : P.height ≤ 1) : I = P := by
  by_contra hne
  have hlt : I < P := lt_of_le_of_ne hIP hne
  have hIheight : I.height < 1 :=
    (Ideal.height_le_iff (n := 1)).mp hP I inferInstance hlt
  have hzero : I.height = 0 := Order.lt_one_iff.mp hIheight
  have hbad : (⊥ : Ideal R).height < (0 : ℕ∞) :=
    (Ideal.height_le_iff (n := 0)).mp (by simp [hzero]) ⊥ inferInstance
      (bot_lt_iff_ne_bot.mpr hI)
  exact (not_lt_of_ge bot_le) hbad

end Nagata.Workers.W30

end

section

/-! Homogeneous equations for actual homogeneous height-one prime ideals. -/
namespace Nagata.Workers.W30
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ K : Type*} [Field K]

/-- An actual nonzero homogeneous element of a prime ideal has an irreducible
homogeneous factor in that ideal. -/
theorem homogeneous_prime_factor_in_ideal (P : Ideal (MvPolynomial σ K)) [hP : P.IsPrime]
    {x : MvPolynomial σ K} {d : ℕ} (hx : x ∈ P) (hx0 : x ≠ 0)
    (hhom : x.IsHomogeneous d) :
    ∃ f : MvPolynomial σ K, f ∈ P ∧ Irreducible f ∧ f.IsHomogeneous f.totalDegree := by
  obtain ⟨L,hL,hprod⟩ := exists_homogeneous_irreducible_factors x hx0 hhom
  have hmem : L.prod ∈ P := P.mem_of_dvd hprod.dvd' hx
  obtain ⟨f,hf,hfP⟩ := (hP.multiset_prod_mem_iff_exists_mem L).mp hmem
  exact ⟨f,hfP,hL f hf⟩

/-- Every nonzero homogeneous prime ideal of height at most one is generated
by an irreducible homogeneous polynomial of positive degree. -/
theorem homogeneous_height_one_prime_generator (P : Ideal (MvPolynomial σ K))
    [hP : P.IsPrime] (hP0 : P ≠ ⊥) (hheight : P.height ≤ 1)
    (hhom : P.IsHomogeneous (homogeneousSubmodule σ K)) :
    ∃ f : MvPolynomial σ K, Prime f ∧ f.IsHomogeneous f.totalDegree ∧
      0 < f.totalDegree ∧ P = Ideal.span {f} := by
  obtain ⟨x,hx,hx0⟩ := P.ne_bot_iff.mp hP0
  have hcompEq (D : DirectSum.Decomposition (homogeneousSubmodule σ K)) :
      (D.decompose' x x.totalDegree : MvPolynomial σ K) = homogeneousComponent x.totalDegree x := by
    rw [Subsingleton.elim D MvPolynomial.decomposition,
      MvPolynomial.decomposition.decompose'_apply]
  have hcomp := (hhom.mem_iff.mp hx) x.totalDegree
  rw [← DirectSum.Decomposition.decompose'_eq, hcompEq] at hcomp
  obtain ⟨f,hf,hfirr,hfhom⟩ := homogeneous_prime_factor_in_ideal P hcomp
    (topHomogeneousComponent_ne_zero hx0) (homogeneousComponent_isHomogeneous _ _)
  have hfprime : Prime f := UniqueFactorizationMonoid.irreducible_iff_prime.mp hfirr
  let : (Ideal.span ({f} : Set (MvPolynomial σ K))).IsPrime :=
    (Ideal.span_singleton_prime hfprime.ne_zero).mpr hfprime
  refine ⟨f,hfprime,hfhom,degree_pos_of_nonzero_nonunit hfprime.ne_zero hfprime.not_isUnit,?_⟩
  exact (nonzero_prime_eq_of_le_height_one
    (fun h => hfprime.ne_zero (Ideal.span_singleton_eq_bot.mp h))
    ((Ideal.span_singleton_le_iff_mem P).mpr hf) hheight).symm

end Nagata.Workers.W30

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_NormalCharts
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
attribute [-simp] _root_.OAI.Nagata.Workers.W17.affineCoordinateMotion_eval
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Analytic normal charts and their invertible Jacobians; Multiplicity in analytic normal charts; Equations for the inverse analytic normal chart
-/

section

/-!
# A genuine local analytic normal-coordinate chart
-/

noncomputable section
namespace Nagata.Workers.W28

theorem planePolynomialEval_analyticAt (G : MvPolynomial (Fin 2) ℂ)
    (p : ComplexPlane) : AnalyticAt ℂ (planePolynomialEval G) p := by
  obtain ⟨q, hq, hz⟩ := polynomial_order_implies_analytic_order G p 0
    (Nagata.AffineMultiplicity.orderAtLeast_zero _ _)
  exact hq.analyticAt

theorem polynomialNormalCoordinates_analyticAt (G : MvPolynomial (Fin 2) ℂ)
    (p : ComplexPlane) : AnalyticAt ℂ (polynomialNormalCoordinates G) p := by
  exact ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt p).prod
    (planePolynomialEval_analyticAt G p)

/-- If the actual Jacobian of `(ζ,G)` is nonsingular, it provides an open
local chart whose inverse is analytic at the image of the marked point.
No abstract geometric object or prescribed chart-existence field is assumed. -/
theorem exists_analytic_normal_chart
    (G : MvPolynomial (Fin 2) ℂ) (p : ComplexPlane)
    (hdet : (fderiv ℂ (polynomialNormalCoordinates G) p).det ≠ 0) :
    ∃ e : OpenPartialHomeomorph ComplexPlane ComplexPlane,
      (e : ComplexPlane → ComplexPlane) = polynomialNormalCoordinates G ∧
      p ∈ e.source ∧
      AnalyticAt ℂ e.symm (polynomialNormalCoordinates G p) := by
  let D := fderiv ℂ (polynomialNormalCoordinates G) p
  let L : ComplexPlane ≃L[ℂ] ComplexPlane :=
    D.toContinuousLinearEquivOfDetNeZero hdet
  have hL : (L : ComplexPlane →L[ℂ] ComplexPlane) = D :=
    D.coe_toContinuousLinearEquivOfDetNeZero hdet
  have ha := polynomialNormalCoordinates_analyticAt G p
  have hd : HasStrictFDerivAt (polynomialNormalCoordinates G)
      (L : ComplexPlane →L[ℂ] ComplexPlane) p := by
    rw [hL]
    exact ha.hasStrictFDerivAt
  let e := hd.toOpenPartialHomeomorph (polynomialNormalCoordinates G)
  have he : (e : ComplexPlane → ComplexPlane) = polynomialNormalCoordinates G := rfl
  have hp : p ∈ e.source := hd.mem_toOpenPartialHomeomorph_source
  refine ⟨e, he, hp, ?_⟩
  have hi : AnalyticAt ℂ e.symm (e p) :=
    e.analyticAt_symm' hp (by simpa only [he] using ha) (by simpa only [he] using hL.symm)
  simpa only [he] using hi

end Nagata.Workers.W28

end
end

section

noncomputable section
namespace Nagata.Workers.W28
open scoped Topology

/-- At any actual point of the inverse chart, normal rescaling transports
polynomial ordinary multiplicity to the rescaled local analytic function.
The polynomial point in the hypothesis is the actual inverse image of `(u,s*w)`. -/
theorem polynomial_order_in_rescaled_inverse_chart
    (P : MvPolynomial (Fin 2) ℂ)
    (e : OpenPartialHomeomorph ComplexPlane ComplexPlane)
    (s : ℂ) (q : ComplexPlane) (m : ℕ)
    (he : AnalyticAt ℂ e.symm (analyticNormalScale s q))
    (hP : Nagata.AffineMultiplicity.orderAtLeast
      (fun i : Fin 2 => if i = 0 then (e.symm (analyticNormalScale s q)).1
        else (e.symm (analyticNormalScale s q)).2) m P) :
    HasAnalyticOrderAtLeast (𝕜 := ℂ)
      ((planePolynomialEval P ∘ e.symm) ∘ analyticNormalScale s) q m := by
  have h := polynomial_order_implies_analytic_order P (e.symm (analyticNormalScale s q)) m hP
  exact (h.comp he).comp (analyticNormalScale_analyticAt s q)

end Nagata.Workers.W28

end
end

section

noncomputable section
namespace Nagata.Workers.W28

/-- Algebraic partial derivatives agree with the complex Fréchet derivative. -/
theorem planePolynomialEval_hasFDerivAt (G : MvPolynomial (Fin 2) ℂ)
    (p : ComplexPlane) :
    HasFDerivAt (planePolynomialEval G) (polynomialGradient G p) p := by
  induction G using MvPolynomial.induction_on with
  | C a =>
      have hf : planePolynomialEval (MvPolynomial.C a) = fun _ : ComplexPlane => a := by
        funext z
        simp [planePolynomialEval]
      have hg : polynomialGradient (MvPolynomial.C a) p = 0 := by
        apply ContinuousLinearMap.ext
        intro z
        simp [polynomialGradient, planePolynomialEval]
      rw [hf, hg]
      exact hasFDerivAt_const (𝕜 := ℂ) a p
  | add P Q hP hQ =>
      have hf : planePolynomialEval (P + Q) = fun z => planePolynomialEval P z + planePolynomialEval Q z := by
        funext z
        simp [planePolynomialEval]
      have hg : polynomialGradient (P + Q) p = polynomialGradient P p + polynomialGradient Q p := by
        apply ContinuousLinearMap.ext
        intro z
        simp [polynomialGradient, planePolynomialEval]
        ring
      rw [hf, hg]
      exact hP.add hQ
  | mul_X P i hP =>
      fin_cases i
      · have hf : planePolynomialEval (P * MvPolynomial.X 0) = fun z => planePolynomialEval P z * z.1 := by
          funext z
          simp [planePolynomialEval]
        have hg : polynomialGradient (P * MvPolynomial.X 0) p =
            planePolynomialEval P p • ContinuousLinearMap.fst ℂ ℂ ℂ +
              p.1 • polynomialGradient P p := by
          apply ContinuousLinearMap.ext
          intro z
          simp [polynomialGradient, planePolynomialEval]
          ring
        change HasFDerivAt (planePolynomialEval (P * MvPolynomial.X (0 : Fin 2))) (polynomialGradient (P * MvPolynomial.X (0 : Fin 2)) p) p
        rw [hf, hg]
        exact hP.mul ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt (x := p))
      · have hf : planePolynomialEval (P * MvPolynomial.X 1) = fun z => planePolynomialEval P z * z.2 := by
          funext z
          simp [planePolynomialEval]
        have hg : polynomialGradient (P * MvPolynomial.X 1) p =
            planePolynomialEval P p • ContinuousLinearMap.snd ℂ ℂ ℂ +
              p.2 • polynomialGradient P p := by
          apply ContinuousLinearMap.ext
          intro z
          simp [polynomialGradient, planePolynomialEval]
          ring
        change HasFDerivAt (planePolynomialEval (P * MvPolynomial.X (1 : Fin 2))) (polynomialGradient (P * MvPolynomial.X (1 : Fin 2)) p) p
        rw [hf, hg]
        exact hP.mul ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt (x := p))

theorem polynomialNormalCoordinates_hasFDerivAt
    (G : MvPolynomial (Fin 2) ℂ) (p : ComplexPlane) :
    HasFDerivAt (polynomialNormalCoordinates G)
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod (polynomialGradient G p)) p :=
  ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt).prodMk
    (planePolynomialEval_hasFDerivAt G p)

/-- Exact Jacobian identity: det D(X,G) = ∂G/∂Y. -/
theorem polynomialNormalCoordinates_det
    (G : MvPolynomial (Fin 2) ℂ) (p : ComplexPlane) :
    (fderiv ℂ (polynomialNormalCoordinates G) p).det =
      planePolynomialEval (MvPolynomial.pderiv 1 G) p := by
  rw [(polynomialNormalCoordinates_hasFDerivAt G p).fderiv]
  change LinearMap.det
    (((ContinuousLinearMap.fst ℂ ℂ ℂ).prod (polynomialGradient G p)).toLinearMap) = _
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℂ)]
  rw [Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, polynomialGradient,
    Module.Basis.coe_finTwoProd_repr]

/-- A nonzero actual normal partial derivative supplies the local analytic chart. -/
theorem exists_analytic_normal_chart_of_partial_ne_zero
    (G : MvPolynomial (Fin 2) ℂ) (p : ComplexPlane)
    (hpartial : planePolynomialEval (MvPolynomial.pderiv 1 G) p ≠ 0) :
    ∃ e : OpenPartialHomeomorph ComplexPlane ComplexPlane,
      (e : ComplexPlane → ComplexPlane) = polynomialNormalCoordinates G ∧
      p ∈ e.source ∧
      AnalyticAt ℂ e.symm (polynomialNormalCoordinates G p) := by
  apply exists_analytic_normal_chart G p
  rwa [polynomialNormalCoordinates_det]

end Nagata.Workers.W28

end
end

section

noncomputable section
namespace Nagata.Workers.W28

/-- The defining polynomial evaluated in genuine normal coordinates is exactly
that normal coordinate, as an identity throughout the chart target. -/
theorem inverse_normal_chart_equation
    (G : MvPolynomial (Fin 2) ℂ)
    (e : OpenPartialHomeomorph ComplexPlane ComplexPlane)
    (he : (e : ComplexPlane → ComplexPlane) = polynomialNormalCoordinates G)
    (q : ComplexPlane) (hq : q ∈ e.target) : planePolynomialEval G (e.symm q) = q.2 := by
  have h := congrArg Prod.snd (e.right_inv hq)
  simpa only [he, polynomialNormalCoordinates] using h

/-- Exact defining-equation identity after the normal degeneration substitution. -/
theorem rescaled_inverse_normal_chart_equation
    (G : MvPolynomial (Fin 2) ℂ)
    (e : OpenPartialHomeomorph ComplexPlane ComplexPlane)
    (he : (e : ComplexPlane → ComplexPlane) = polynomialNormalCoordinates G)
    (s : ℂ) (q : ComplexPlane) (hq : analyticNormalScale s q ∈ e.target) :
    planePolynomialEval G (e.symm (analyticNormalScale s q)) = s * q.2 :=
  inverse_normal_chart_equation G e he (analyticNormalScale s q) hq

end Nagata.Workers.W28

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_LineGeometry
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Linear forms, projective minors, and coordinate line ideals
-/

section

/-! The scalar normal-differential input: a nonzero linear functional over a
field is onto. This proves the linear algebra; smoothness must supply the
actual nonzero differential of the chosen local curve equation. -/
namespace Nagata.Workers.W14

/-- Every nonzero linear functional realizes every prescribed scalar. -/
theorem nonzero_linearFunctional_surjective {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (L : V →ₗ[K] K) (hL : L ≠ 0) :
    Function.Surjective L := by
  classical
  obtain ⟨v, hv⟩ : ∃ v, L v ≠ 0 := by
    by_contra hn
    apply hL
    apply LinearMap.ext
    intro v
    exact Classical.not_not.mp (fun h => hn ⟨v, h⟩)
  intro c
  refine ⟨(c / L v) • v, ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ c hv]

end Nagata.Workers.W14

end

section

/-! Coordinate algebra behind the projective separation minors. -/
noncomputable section
namespace Nagata.Workers.W14

/-- Vanishing of all two by two minors against a nonzero vector implies
proportionality, over the actual coefficient field. -/
theorem exists_smul_of_all_minors_zero {K ι : Type*} [Field K]
    (u v : ι → K) (hv : v ≠ 0)
    (hminor : ∀ a b, u a * v b - u b * v a = 0) :
    ∃ c : K, c • v = u := by
  classical
  obtain ⟨b, hb⟩ : ∃ b, v b ≠ 0 := by
    by_contra hnone
    apply hv
    funext b
    exact Classical.not_not.mp (fun hb => hnone ⟨b, hb⟩)
  refine ⟨u b / v b, ?_⟩
  funext a
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div]
  exact (div_eq_iff hb).2 (sub_eq_zero.mp (hminor b a))

/-- Scalar-multiple vectors have every two by two minor equal to zero. -/
theorem minor_zero_of_smul {K ι : Type*} [Field K]
    (u v : ι → K) (c : K) (hc : c • v = u) (a b : ι) :
    u a * v b - u b * v a = 0 := by
  have ha : c * v a = u a := congrFun hc a
  have hb : c * v b = u b := congrFun hc b
  rw [← ha, ← hb]
  ring

end Nagata.Workers.W14

end
end

section

/-! A genuine homogeneous degree-one polynomial defines its actual linear
functional; nonzero equations yield nonzero functionals. -/
noncomputable section
namespace Nagata.Workers.W14
open scoped BigOperators

 theorem homogeneous_one_eq_sum {K : Type*} [Field K]
    (L : MvPolynomial (Fin 3) K) (hL : L.IsHomogeneous 1) :
    L = ∑ i : Fin 3, MvPolynomial.monomial (Finsupp.single i 1)
      (L.coeff (Finsupp.single i 1)) := by
  classical
  ext e
  by_cases he : e.degree = 1
  · have hr : e ∈ Set.range (fun i : Fin 3 => Finsupp.single i (1 : ℕ)) := by
      rw [Finsupp.range_single_one]
      exact he
    obtain ⟨i,rfl⟩ := hr
    rw [MvPolynomial.coeff_sum]
    simp [MvPolynomial.coeff_monomial, Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)]
  · have hcoeff : L.coeff e = 0 := by
      by_contra hc
      exact he (by simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using hL hc)
    rw [hcoeff, MvPolynomial.coeff_sum]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hne : Finsupp.single i 1 ≠ e := by
      intro hi
      apply he
      rw [← hi]
      simp
    simp [MvPolynomial.coeff_monomial, hne]

 theorem homogeneousLinearMap_apply {K : Type*} [Field K]
    (L : MvPolynomial (Fin 3) K) (hL : L.IsHomogeneous 1) (v : Fin 3 → K) :
    homogeneousLinearMap L v = MvPolynomial.eval v L := by
  conv_rhs => rw [homogeneous_one_eq_sum L hL]
  simp [homogeneousLinearMap, MvPolynomial.eval_monomial]

 theorem homogeneousLinearMap_ne_zero (L : MvPolynomial (Fin 3) ℂ)
    (hL : L.IsHomogeneous 1) (hne : L ≠ 0) : homogeneousLinearMap L ≠ 0 := by
  intro hz
  apply hne
  apply hL.eq_zero_of_forall_eval_eq_zero
  intro v
  rw [← homogeneousLinearMap_apply L hL, hz]
  rfl

end Nagata.Workers.W14

end
end

section

/-! Actual projective equality and the vanishing of two by two minors. -/
noncomputable section
namespace Nagata.Workers.W14

/-- Distinct actual projective points have a nonzero two by two minor in
any pair of nonzero homogeneous representatives. -/
theorem exists_minor_ne_zero_of_projective_ne {K ι : Type*} [Field K]
    (u v : ι → K) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : Projectivization.mk K u hu ≠ Projectivization.mk K v hv) :
    ∃ a b, u a * v b - u b * v a ≠ 0 := by
  classical
  by_contra hn
  have hminor : ∀ a b, u a * v b - u b * v a = 0 := by
    intro a b
    exact Classical.not_not.mp (fun hh => hn ⟨a, b, hh⟩)
  apply h
  exact (Projectivization.mk_eq_mk_iff' K u v hu hv).2
    (exists_smul_of_all_minors_zero u v hv hminor)

/-- A nonzero two by two minor separates the two genuine projective points. -/
theorem projective_ne_of_minor_ne_zero {K ι : Type*} [Field K]
    (u v : ι → K) (hu : u ≠ 0) (hv : v ≠ 0) (a b : ι)
    (hminor : u a * v b - u b * v a ≠ 0) :
    Projectivization.mk K u hu ≠ Projectivization.mk K v hv := by
  intro heq
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K u v hu hv).1 heq
  exact hminor (minor_zero_of_smul u v c hc a b)

end Nagata.Workers.W14

end
end

section

/-! The actual ideal of the coordinate line X₂=0, with its binary polynomial
restriction and homogeneous degree preserved. -/
noncomputable section
namespace Nagata.Workers.W14

 theorem coordinateLineRestriction_eval (Q : MvPolynomial (Fin 3) ℂ) (v : Fin 2 → ℂ) :
    MvPolynomial.eval v (coordinateLineRestriction Q) =
      MvPolynomial.eval ![v 0,v 1,0] Q := by
  have h : (MvPolynomial.eval v).comp coordinateLineRestriction =
      MvPolynomial.eval ![v 0,v 1,0] := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [coordinateLineRestriction]
    · intro i
      fin_cases i <;> simp [coordinateLineRestriction]
  exact RingHom.congr_fun h Q

 theorem coordinateLineRestriction_homogeneous {Q : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hQ : Q.IsHomogeneous d) : (coordinateLineRestriction Q).IsHomogeneous d := by
  have hcoords : ∀ i : Fin 3,
      (![MvPolynomial.X 0,MvPolynomial.X 1,0] i : MvPolynomial (Fin 2) ℂ).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · exact MvPolynomial.isHomogeneous_X ℂ 0
    · exact MvPolynomial.isHomogeneous_X ℂ 1
    · exact MvPolynomial.isHomogeneous_zero (Fin 2) ℂ 1
  simpa only [coordinateLineRestriction, MvPolynomial.coe_eval₂Hom, one_mul] using hQ.eval₂ MvPolynomial.C
    ![MvPolynomial.X 0,MvPolynomial.X 1,0]
    (fun c => MvPolynomial.isHomogeneous_C (Fin 2) c) hcoords

 theorem polynomialInLastCoordinate_X : polynomialInLastCoordinate (MvPolynomial.X 2) =
    Polynomial.X := by
  simp [polynomialInLastCoordinate, MvPolynomial.renameEquiv_apply,
    MvPolynomial.finSuccEquiv_apply]

 theorem polynomialInLastCoordinate_eval_zero (Q : MvPolynomial (Fin 3) ℂ) :
    (polynomialInLastCoordinate Q).eval 0 =
      MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (coordinateLineRestriction Q) := by
  have h : (Polynomial.evalRingHom (0 : MvPolynomial (Fin 2) ℂ)).comp
      polynomialInLastCoordinate.toRingHom =
      (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)).toRingHom.comp coordinateLineRestriction := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [polynomialInLastCoordinate, coordinateLineRestriction,
        MvPolynomial.renameEquiv_apply, MvPolynomial.finSuccEquiv_apply]
    · intro i
      fin_cases i <;> simp [polynomialInLastCoordinate, coordinateLineRestriction,
        MvPolynomial.renameEquiv_apply, MvPolynomial.finSuccEquiv_apply, Equiv.swap_apply_def]
      all_goals
        change Polynomial.eval 0 (Polynomial.C _) = _
        simp
  exact RingHom.congr_fun h Q

 theorem coordinateLine_dvd_of_restriction_zero (Q : MvPolynomial (Fin 3) ℂ)
    (hQ : coordinateLineRestriction Q = 0) : MvPolynomial.X 2 ∣ Q := by
  rw [← map_dvd_iff polynomialInLastCoordinate, polynomialInLastCoordinate_X]
  apply Polynomial.X_dvd_iff.mpr
  rw [Polynomial.coeff_zero_eq_eval_zero,polynomialInLastCoordinate_eval_zero,hQ]
  simp

end Nagata.Workers.W14

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_LineBases
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Polynomial coordinates and bases on a projective line
-/

section

noncomputable section
open Module
namespace Nagata.W01

variable {K : Type*} [Field K]

/-- Distinct projective points have linearly independent actual representatives. -/
theorem projective_representatives_pair_independent
    (p q : Projectivization K (ProjectivePlaneVector K)) (hpq : p ≠ q) :
    LinearIndependent K ![p.rep, q.rep] := by
  rw [linearIndependent_fin2]
  refine ⟨q.rep_nonzero, ?_⟩
  intro a ha
  apply hpq
  rw [← Projectivization.mk_rep p, ← Projectivization.mk_rep q]
  exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨a, ha⟩

/-- Two distinct points on an actual projective line extend to a basis whose
third vector has linear-form value one. The first two representatives are unchanged. -/
theorem exists_projective_line_basis
    (L : ProjectivePlaneVector K →ₗ[K] K) (hL : L ≠ 0)
    (p q : Projectivization K (ProjectivePlaneVector K))
    (hpq : p ≠ q) (hp : L p.rep = 0) (hq : L q.rep = 0) :
    ∃ b : Basis (Fin 3) K (ProjectivePlaneVector K),
      b 0 = p.rep ∧ b 1 = q.rep ∧ L (b 2) = 1 := by
  classical
  obtain ⟨w, hw⟩ := Nagata.Workers.W14.nonzero_linearFunctional_surjective L hL 1
  have hspan : Submodule.span K (Set.range ![p.rep, q.rep]) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro v ⟨i, rfl⟩
    fin_cases i <;> simpa [LinearMap.mem_ker] using (by assumption : L _ = 0)
  have hwspan : w ∉ Submodule.span K (Set.range ![p.rep, q.rep]) := by
    intro h
    have hz : L w = 0 := hspan h
    exact one_ne_zero (hw.symm.trans hz)
  have hli : LinearIndependent K (Fin.snoc ![p.rep, q.rep] w) :=
    linearIndependent_finSnoc.mpr
      ⟨projective_representatives_pair_independent p q hpq, hwspan⟩
  let b := basisOfPiSpaceOfLinearIndependent hli
  have hb : (b : Fin 3 → ProjectivePlaneVector K) = Fin.snoc ![p.rep, q.rep] w :=
    coe_basisOfPiSpaceOfLinearIndependent hli
  refine ⟨b, ?_, ?_, ?_⟩
  · change (b : Fin 3 → ProjectivePlaneVector K) 0 = _
    rw [hb]
    rfl
  · change (b : Fin 3 → ProjectivePlaneVector K) 1 = _
    rw [hb]
    rfl
  · change L ((b : Fin 3 → ProjectivePlaneVector K) 2) = _
    rw [hb]
    exact hw

/-- In an adapted actual basis, linear-form evaluation is exactly the third coordinate. -/
theorem adapted_basis_third_coordinate
    (L : ProjectivePlaneVector K →ₗ[K] K)
    (b : Basis (Fin 3) K (ProjectivePlaneVector K))
    (h0 : L (b 0) = 0) (h1 : L (b 1) = 0) (h2 : L (b 2) = 1)
    (v : ProjectivePlaneVector K) : b.repr v 2 = L v := by
  have h := congrArg L (b.sum_repr v)
  rw [Fin.sum_univ_three] at h
  simpa only [map_add, map_smul, h0, h1, h2, smul_eq_mul, mul_zero, mul_one, zero_add] using h

/-- Three distinct zeros of a nonzero projective linear form admit the exact
normalization needed for binary polynomial restriction, with neither coefficient zero. -/
theorem exists_three_projective_zeros_basis
    (L : ProjectivePlaneVector K →ₗ[K] K) (hL : L ≠ 0)
    (p₀ p₁ p₂ : Projectivization K (ProjectivePlaneVector K))
    (h01 : p₀ ≠ p₁) (h20 : p₂ ≠ p₀) (h21 : p₂ ≠ p₁)
    (h0 : L p₀.rep = 0) (h1 : L p₁.rep = 0) (h2 : L p₂.rep = 0) :
    ∃ (b : Basis (Fin 3) K (ProjectivePlaneVector K)) (a c : K),
      b 0 = p₀.rep ∧ b 1 = p₁.rep ∧ L (b 2) = 1 ∧
      a ≠ 0 ∧ c ≠ 0 ∧ p₂.rep = a • b 0 + c • b 1 := by
  obtain ⟨b, hb0, hb1, hb2⟩ := exists_projective_line_basis L hL p₀ p₁ h01 h0 h1
  have hL0 : L (b 0) = 0 := hb0 ▸ h0
  have hL1 : L (b 1) = 0 := hb1 ▸ h1
  have hz : b.repr p₂.rep 2 = 0 := by
    rw [adapted_basis_third_coordinate L b hL0 hL1 hb2, h2]
  have hex : p₂.rep = (b.repr p₂.rep 0) • b 0 + (b.repr p₂.rep 1) • b 1 := by
    have he := (b.sum_repr p₂.rep).symm
    rw [Fin.sum_univ_three] at he
    simpa only [hz, zero_smul, add_zero] using he
  have ha : b.repr p₂.rep 0 ≠ 0 := by
    intro ha
    have he : (b.repr p₂.rep 1) • p₁.rep = p₂.rep := by
      simpa [ha, hb1] using hex.symm
    apply h21
    rw [← Projectivization.mk_rep p₂, ← Projectivization.mk_rep p₁]
    exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨_, he⟩
  have hc : b.repr p₂.rep 1 ≠ 0 := by
    intro hc
    have he : (b.repr p₂.rep 0) • p₀.rep = p₂.rep := by
      simpa [hc, hb0] using hex.symm
    apply h20
    rw [← Projectivization.mk_rep p₂, ← Projectivization.mk_rep p₀]
    exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨_, he⟩
  exact ⟨b, _, _, hb0, hb1, hb2, ha, hc, hex⟩

end Nagata.W01

end
end

section

noncomputable section
open Module MvPolynomial
open scoped BigOperators
namespace Nagata.W01

theorem linearCoordinate_homogeneous
    (T : ComplexPlaneVector →ₗ[ℂ] ComplexPlaneVector) (j : Fin 3) :
    (linearCoordinate T j).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro i _
  exact isHomogeneous_C_mul_X _ _

/-- Linear coordinate substitution preserves the exact homogeneous degree. -/
theorem linearSubstitution_homogeneous
    (T : ComplexPlaneVector →ₗ[ℂ] ComplexPlaneVector) {P : PlanePolynomial} {d : ℕ}
    (hP : P.IsHomogeneous d) : (linearSubstitution T P).IsHomogeneous d := by
  simpa only [linearSubstitution, aeval_def, algebraMap_eq, one_mul] using
    hP.eval₂ (C : ℂ →+* PlanePolynomial) (linearCoordinate T)
      (fun r => isHomogeneous_C _ r) (linearCoordinate_homogeneous T)

/-- Invertible linear coordinates preserve and reflect homogeneous degree. -/
theorem polynomialCoordinateEquiv_homogeneous_iff
    (e : ComplexPlaneVector ≃ₗ[ℂ] ComplexPlaneVector) (P : PlanePolynomial) (d : ℕ) :
    (polynomialCoordinateEquiv e P).IsHomogeneous d ↔ P.IsHomogeneous d := by
  constructor
  · intro h
    have hh := linearSubstitution_homogeneous e.symm.toLinearMap h
    simpa only [polynomialCoordinateEquiv_apply, linearSubstitution_inverse] using hh
  · exact linearSubstitution_homogeneous e.toLinearMap

/-- Divisibility is preserved and reflected by the actual coordinate automorphism. -/
theorem polynomialCoordinateEquiv_dvd_iff
    (e : ComplexPlaneVector ≃ₗ[ℂ] ComplexPlaneVector) (P Q : PlanePolynomial) :
    polynomialCoordinateEquiv e P ∣ polynomialCoordinateEquiv e Q ↔ P ∣ Q := by
  constructor
  · intro h
    have hh := map_dvd (polynomialCoordinateEquiv e).symm h
    simpa only [AlgEquiv.symm_apply_apply] using hh
  · exact map_dvd (polynomialCoordinateEquiv e)

/-- The literal requested sum-of-coordinates substitution on each variable. -/
theorem basisPolynomialChange_X
    (b : Basis (Fin 3) ℂ ComplexPlaneVector) (j : Fin 3) :
    basisPolynomialChange b (X j) = ∑ i : Fin 3, C (b i j) * X i := by
  rw [basisPolynomialChange, polynomialCoordinateEquiv_apply, linearSubstitution_X]
  unfold linearCoordinate
  apply Finset.sum_congr rfl
  intro i _
  have hi : b.equivFun.symm (Pi.single i 1) = b i := by
    rw [b.equivFun_symm_apply]
    simp [Pi.single_apply]
  rw [show b.equivFun.symm.toLinearMap (Pi.single i 1) = b i from hi]

end Nagata.W01

end
end

section

/-! Projective and polynomial consequences of the proved actual basis normalization. -/
noncomputable section
open Module MvPolynomial
open scoped BigOperators
namespace Nagata.W01

@[simp] theorem basisPolynomialChange_homogeneous_iff
    (b : Basis (Fin 3) ℂ ComplexPlaneVector) (P : PlanePolynomial) (d : ℕ) :
    (basisPolynomialChange b P).IsHomogeneous d ↔ P.IsHomogeneous d :=
  polynomialCoordinateEquiv_homogeneous_iff b.equivFun.symm P d

@[simp] theorem basisPolynomialChange_dvd_iff
    (b : Basis (Fin 3) ℂ ComplexPlaneVector) (P Q : PlanePolynomial) :
    basisPolynomialChange b P ∣ basisPolynomialChange b Q ↔ P ∣ Q :=
  polynomialCoordinateEquiv_dvd_iff b.equivFun.symm P Q

/-- The coordinate automorphism equals the literal requested polynomial substitution. -/
theorem basisPolynomialChange_eq_eval₂
    (b : Basis (Fin 3) ℂ ComplexPlaneVector) (P : PlanePolynomial) :
    basisPolynomialChange b P =
      eval₂ C (fun j => ∑ i : Fin 3, C (b i j) * X i) P := by
  have hh : (basisPolynomialChange b).toAlgHom =
      aeval (fun j => ∑ i : Fin 3, C (b i j) * X i) := by
    apply MvPolynomial.algHom_ext
    intro j
    simpa only [AlgEquiv.coe_toAlgHom, aeval_X] using basisPolynomialChange_X b j
  exact DFunLike.congr_fun hh P

/-- Coordinate values of the original basis vectors are exact, not merely proportional. -/
theorem basis_equivFun_vector (b : Basis (Fin 3) ℂ ComplexPlaneVector) (i : Fin 3) :
    b.equivFun (b i) = Pi.single i 1 := by
  ext j
  simp [Pi.single_apply, eq_comm]

/-- The third projective zero has two nonzero actual coordinates on the normalized line. -/
theorem exists_three_projective_zero_coordinates
    (L : ComplexPlaneVector →ₗ[ℂ] ℂ) (hL : L ≠ 0)
    (p₀ p₁ p₂ : Projectivization ℂ ComplexPlaneVector)
    (h01 : p₀ ≠ p₁) (h20 : p₂ ≠ p₀) (h21 : p₂ ≠ p₁)
    (h0 : L p₀.rep = 0) (h1 : L p₁.rep = 0) (h2 : L p₂.rep = 0) :
    ∃ (b : Basis (Fin 3) ℂ ComplexPlaneVector) (a c : ℂ),
      b 0 = p₀.rep ∧ b 1 = p₁.rep ∧ L (b 2) = 1 ∧ a ≠ 0 ∧ c ≠ 0 ∧
      b.equivFun p₀.rep = ![1, 0, 0] ∧
      b.equivFun p₁.rep = ![0, 1, 0] ∧ b.equivFun p₂.rep = ![a, c, 0] := by
  obtain ⟨b, a, c, hb0, hb1, hb2, ha, hc, hp2⟩ :=
    exists_three_projective_zeros_basis L hL p₀ p₁ p₂ h01 h20 h21 h0 h1 h2
  refine ⟨b, a, c, hb0, hb1, hb2, ha, hc, ?_, ?_, ?_⟩
  · rw [← hb0, basis_equivFun_vector]
    ext i
    fin_cases i <;> simp
  · rw [← hb1, basis_equivFun_vector]
    ext i
    fin_cases i <;> simp
  · rw [hp2, map_add, map_smul, map_smul, basis_equivFun_vector, basis_equivFun_vector]
    ext i
    fin_cases i <;> simp

/-- An arbitrary polynomial has the same value in normalized coordinates and at
the original genuine representative; in particular vanishing is transported. -/
theorem basisPolynomialChange_eval_at_coordinates
    (b : Basis (Fin 3) ℂ ComplexPlaneVector) (P : PlanePolynomial)
    (p : Projectivization ℂ ComplexPlaneVector) (v : ComplexPlaneVector)
    (hv : b.equivFun p.rep = v) :
    eval v (basisPolynomialChange b P) = eval p.rep P := by
  rw [basisPolynomialChange_eval, ← hv, LinearEquiv.symm_apply_apply]

/-- The transformed actual linear form is exactly the third variable when the
basis has linear-form values 0,0,1. -/
theorem basisPolynomialChange_linearForm_eq_X_two
    (b : Basis (Fin 3) ℂ ComplexPlaneVector)
    (L : ComplexPlaneVector →ₗ[ℂ] ℂ) (P : PlanePolynomial)
    (hP : ∀ v, eval v P = L v)
    (h0 : L (b 0) = 0) (h1 : L (b 1) = 0) (h2 : L (b 2) = 1) :
    basisPolynomialChange b P = X 2 := by
  let : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  apply MvPolynomial.funext
  intro v
  rw [basisPolynomialChange_eval, hP, eval_X]
  rw [← adapted_basis_third_coordinate L b h0 h1 h2]
  change b.equivFun (b.equivFun.symm v) 2 = v 2
  rw [LinearEquiv.apply_symm_apply]

end Nagata.W01

end
end

section

/-! The connected normalization theorem starts with an actual homogeneous
linear polynomial and three distinct actual projective zeros. No normalized
arrangement, linear-form representation, or coordinate-change property is assumed. -/
noncomputable section
open Module MvPolynomial
namespace Nagata.W01

/-- An actual projective linear equation and three distinct zeros admit the
proved coordinate arrangement and the literal equation X2, retaining both first reps. -/
theorem exists_homogeneous_line_normalization
    (P : PlanePolynomial) (hP : P.IsHomogeneous 1) (hne : P ≠ 0)
    (p₀ p₁ p₂ : Projectivization ℂ ComplexPlaneVector)
    (h01 : p₀ ≠ p₁) (h20 : p₂ ≠ p₀) (h21 : p₂ ≠ p₁)
    (h0 : eval p₀.rep P = 0) (h1 : eval p₁.rep P = 0) (h2 : eval p₂.rep P = 0) :
    ∃ (b : Basis (Fin 3) ℂ ComplexPlaneVector) (a c : ℂ),
      b 0 = p₀.rep ∧ b 1 = p₁.rep ∧ a ≠ 0 ∧ c ≠ 0 ∧
      b.equivFun p₀.rep = ![1, 0, 0] ∧ b.equivFun p₁.rep = ![0, 1, 0] ∧
      b.equivFun p₂.rep = ![a, c, 0] ∧ basisPolynomialChange b P = X 2 := by
  let L := Nagata.Workers.W14.homogeneousLinearMap P
  have hL : L ≠ 0 := Nagata.Workers.W14.homogeneousLinearMap_ne_zero P hP hne
  have hLeval : ∀ v, L v = eval v P :=
    Nagata.Workers.W14.homogeneousLinearMap_apply P hP
  obtain ⟨b, a, c, hb0, hb1, hb2, ha, hc, hp0, hp1, hp2⟩ :=
    exists_three_projective_zero_coordinates L hL p₀ p₁ p₂ h01 h20 h21
      ((hLeval _).trans h0) ((hLeval _).trans h1) ((hLeval _).trans h2)
  refine ⟨b, a, c, hb0, hb1, ha, hc, hp0, hp1, hp2, ?_⟩
  apply basisPolynomialChange_linearForm_eq_X_two b L P (fun v => (hLeval v).symm)
  · rw [hb0, hLeval, h0]
  · rw [hb1, hLeval, h1]
  · exact hb2

end Nagata.W01

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_MovingConfigurations
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Polynomial motion of tuples, exceptional parameters, and gradients
-/

section

/-! One finite exceptional parameter set for a finite family of polynomial
nonvanishing conditions. The exceptional set explicitly excludes parameter zero
when every condition is nonzero there. -/
noncomputable section
namespace Nagata.Workers.W14

/-- Finitely many polynomial conditions, valid at zero, remain valid outside
one finite union of their actual root sets. -/
theorem finite_polynomial_exceptions {K ι : Type*} [Field K] [Fintype ι]
    (P : ι → Polynomial K) (hP : ∀ i, (P i).eval 0 ≠ 0) :
    ∃ E : Finset K, 0 ∉ E ∧ ∀ s ∉ E, ∀ i, (P i).eval s ≠ 0 := by
  classical
  have hne : ∀ i, P i ≠ 0 := by
    intro i hi
    exact hP i (by simp [hi])
  let E : Finset K := Finset.univ.biUnion (fun i => (P i).roots.toFinset)
  have hmem : ∀ s, s ∈ E ↔ ∃ i, (P i).eval s = 0 := by
    intro s
    constructor
    · intro hs
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hs
      exact ⟨i, (Polynomial.mem_roots (hne i)).mp (Multiset.mem_toFinset.mp hi)⟩
    · rintro ⟨i, hi⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hne i)).mpr hi)⟩
  refine ⟨E, ?_, ?_⟩
  · intro hz
    obtain ⟨i, hi⟩ := (hmem 0).1 hz
    exact hP i hi
  · intro s hs i hi
    exact hs ((hmem s).2 ⟨i, hi⟩)

end Nagata.Workers.W14

end
end

section

/-! Polynomial-coordinate nonvanishing and minor separation outside one finite
parameter set. The projective interpretation is proved separately. -/
noncomputable section
namespace Nagata.Workers.W14

/-- A tuple of polynomial vectors with nonzero coordinates and pair-separating
minors at zero preserves both properties off one finite root set. -/
theorem polynomial_motion_separated_cofinite {K : Type*} [Field K] {r n : ℕ}
    (P : Fin r → Fin n → Polynomial K)
    (hzero : ∀ i, evaluateMotion P 0 i ≠ 0)
    (hsep : ∀ i j, i ≠ j → ∃ a b,
      evaluateMotion P 0 i a * evaluateMotion P 0 j b -
        evaluateMotion P 0 i b * evaluateMotion P 0 j a ≠ 0) :
    ∃ E : Finset K, 0 ∉ E ∧
      (∀ s ∉ E, ∀ i, evaluateMotion P s i ≠ 0) ∧
      ∀ s ∉ E, ∀ i j, i ≠ j → ∃ a b,
        evaluateMotion P s i a * evaluateMotion P s j b -
          evaluateMotion P s i b * evaluateMotion P s j a ≠ 0 := by
  classical
  have hcoord : ∀ i, ∃ c, evaluateMotion P 0 i c ≠ 0 := by
    intro i
    by_contra hn
    apply hzero i
    funext c
    exact Classical.not_not.mp (fun hc => hn ⟨c, hc⟩)
  choose c hc using hcoord
  let Pairs := {z : Fin r × Fin r // z.1 ≠ z.2}
  have hpairs : ∀ z : Pairs, ∃ a b,
      evaluateMotion P 0 z.val.1 a * evaluateMotion P 0 z.val.2 b -
        evaluateMotion P 0 z.val.1 b * evaluateMotion P 0 z.val.2 a ≠ 0 :=
    fun z => hsep z.val.1 z.val.2 z.property
  choose a b hab using hpairs
  let tests : Fin r ⊕ Pairs → Polynomial K := Sum.elim
    (fun i => P i (c i))
    (fun z => P z.val.1 (a z) * P z.val.2 (b z) -
      P z.val.1 (b z) * P z.val.2 (a z))
  have htests : ∀ z, (tests z).eval 0 ≠ 0 := by
    intro z
    cases z with
    | inl i => exact hc i
    | inr z => simpa [tests, evaluateMotion] using hab z
  obtain ⟨E, hE0, hE⟩ := finite_polynomial_exceptions tests htests
  refine ⟨E, hE0, ?_, ?_⟩
  · intro s hs i hz
    apply hE s hs (Sum.inl i)
    exact congrFun hz (c i)
  · intro s hs i j hne
    let z : Pairs := ⟨(i, j), hne⟩
    refine ⟨a z, b z, ?_⟩
    simpa [tests, evaluateMotion, z] using hE s hs (Sum.inr z)

end Nagata.Workers.W14

end
end

section

/-!
# Cofinite validity of actual moving projective configurations

For the affine-linear motions in manuscript §1, Proposition
`prop:normal-polynomial`, distinctness at parameter zero supplies nonzero
coordinate and minor polynomials. Their roots form one finite exception set.
All projective points below are Mathlib's actual projectivization quotient.
-/
noncomputable section
namespace Nagata.Workers.W14

/-- Polynomial representative motions whose classes are distinct at zero
remain nonzero and pairwise projectively distinct outside one finite set.
The same finite set controls every representative and every pair simultaneously. -/
theorem polynomial_projective_motion_cofinite {K : Type*} [Field K] {r n : ℕ}
    (P : Fin r → Fin n → Polynomial K)
    (hzero : ∀ i, evaluateMotion P 0 i ≠ 0)
    (hinj : Function.Injective
      (fun i => Projectivization.mk K (evaluateMotion P 0 i) (hzero i))) :
    ∃ E : Finset K, 0 ∉ E ∧
      ∃ hvalid : ∀ s ∉ E, ∀ i, evaluateMotion P s i ≠ 0,
        ∀ s (hs : s ∉ E), Function.Injective
          (fun i => Projectivization.mk K (evaluateMotion P s i) (hvalid s hs i)) := by
  have hsep : ∀ i j, i ≠ j → ∃ a b,
      evaluateMotion P 0 i a * evaluateMotion P 0 j b -
        evaluateMotion P 0 i b * evaluateMotion P 0 j a ≠ 0 := by
    intro i j hne
    exact exists_minor_ne_zero_of_projective_ne _ _ (hzero i) (hzero j)
      (fun he => hne (hinj he))
  obtain ⟨E, hE0, hvalid, hseparated⟩ :=
    polynomial_motion_separated_cofinite P hzero hsep
  refine ⟨E, hE0, hvalid, ?_⟩
  intro s hs i j hij
  by_contra hne
  obtain ⟨a, b, hm⟩ := hseparated s hs i j hne
  exact projective_ne_of_minor_ne_zero (evaluateMotion P s i)
    (evaluateMotion P s j) (hvalid s hs i) (hvalid s hs j) a b hm hij

end Nagata.Workers.W14

end
end

section

/-! The polynomial chain rule under actual polynomial coordinate substitution. -/
noncomputable section
namespace Nagata.Workers.W14
open scoped BigOperators

 theorem pderiv_polynomial_substitution {K : Type*} [Field K]
    (f : Fin 3 → MvPolynomial (Fin 2) K) (Q : MvPolynomial (Fin 3) K) (j : Fin 2) :
    MvPolynomial.pderiv j (MvPolynomial.eval₂ MvPolynomial.C f Q) =
      ∑ i : Fin 3, MvPolynomial.eval₂ MvPolynomial.C f (MvPolynomial.pderiv i Q) *
        MvPolynomial.pderiv j (f i) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ =>
    simp only [MvPolynomial.eval₂_add, map_add, hP,hQ, add_mul, Finset.sum_add_distrib]
  | mul_X P k hP =>
    fin_cases k <;> simp_all [Pi.single_apply,
      Fin.sum_univ_succ] <;> ring

 theorem eval_pderiv_substitution_eq_zero_of_singular {K : Type*} [Field K]
    (f : Fin 3 → MvPolynomial (Fin 2) K) (Q : MvPolynomial (Fin 3) K)
    (v : Fin 2 → K) (j : Fin 2)
    (hsing : ∀ i, MvPolynomial.eval (fun k => MvPolynomial.eval v (f k))
      (MvPolynomial.pderiv i Q) = 0) :
    MvPolynomial.eval v (MvPolynomial.pderiv j
      (MvPolynomial.eval₂ MvPolynomial.C f Q)) = 0 := by
  rw [pderiv_polynomial_substitution,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_mul]
  have hi : MvPolynomial.eval v (MvPolynomial.eval₂ MvPolynomial.C f
      (MvPolynomial.pderiv i Q)) = 0 := by
    change MvPolynomial.eval v ((MvPolynomial.eval₂Hom MvPolynomial.C f) _) = 0
    rw [MvPolynomial.map_eval₂Hom]
    have hC : (MvPolynomial.eval v).comp MvPolynomial.C = RingHom.id K := by
      ext c
      simp
    rw [hC]
    exact hsing i
  rw [hi,zero_mul]

end Nagata.Workers.W14

end
end

section

/-! Polynomial motions in genuine projective charts and compatibility of
ordinary projective-chart multiplicity with the finite matrix's chart equations. -/
noncomputable section
namespace Nagata.Workers.W14
open Nagata.ProjectiveGeometry

/-- Parameter evaluation commutes with the genuine chart embedding. -/
theorem evaluate_chartPolynomialRepresentatives {r : ℕ} (c : Fin r → Fin 3)
    (p : Fin r × Fin 2 → Polynomial ℂ) (s : ℂ) (i : Fin r) :
    evaluateMotion (chartPolynomialRepresentatives c p) s i =
      chartVector₂ (c i) (fun j => (p (i, j)).eval s) := by
  funext j
  by_cases hj : j = c i
  · subst j
    simp [evaluateMotion, chartPolynomialRepresentatives, chartVector₂]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simp [evaluateMotion, chartPolynomialRepresentatives, chartVector₂]

/-- Validity of distinct polynomial affine-chart configurations outside one
finite exceptional parameter set, with no restriction on the polynomial degrees. -/
theorem chart_polynomial_motion_cofinite {r : ℕ} (c : Fin r → Fin 3)
    (p : Fin r × Fin 2 → Polynomial ℂ)
    (hbase : Function.Injective
      (configurationChartEmbedding c (fun ij => (p ij).eval 0))) :
    ∃ E : Finset ℂ, 0 ∉ E ∧ ∀ s ∉ E, Function.Injective
      (configurationChartEmbedding c (fun ij => (p ij).eval s)) := by
  let P := chartPolynomialRepresentatives c p
  have hzero : ∀ i, evaluateMotion P 0 i ≠ 0 := by
    intro i
    rw [evaluate_chartPolynomialRepresentatives]
    exact chartVector₂_ne_zero _ _
  have hinj : Function.Injective
      (fun i => Projectivization.mk ℂ (evaluateMotion P 0 i) (hzero i)) := by
    unfold configurationChartEmbedding chartPoint₂ at hbase
    simpa only [P, evaluate_chartPolynomialRepresentatives] using hbase
  obtain ⟨E, hE0, hvalid, hdistinct⟩ := polynomial_projective_motion_cofinite P hzero hinj
  refine ⟨E, hE0, ?_⟩
  intro s hs
  unfold configurationChartEmbedding chartPoint₂
  simpa only [P, evaluate_chartPolynomialRepresentatives] using hdistinct s hs

/-- A projective multiplicity lower bound gives exactly the direct chart order
used by the global homogeneous coefficient matrix, at a normalized chart point. -/
theorem order_directChart_of_multiplicity {F : MvPolynomial (Fin 3) ℂ}
    (c : Fin 3) (z : Fin 2 → ℂ) (m : ℕ)
    (h : multiplicityAtLeast F (chartPoint₂ c z) m) :
    Nagata.AffineMultiplicity.orderAtLeast z m (Nagata.W27.directChartHom c F) := by
  have hchart := h c (chartPoint₂_coordinate_ne_zero c z)
  have htwo := (orderAtLeast_chartDehomogenize₂_iff c (chartPoint₂ c z) F m).2 hchart
  rw [chartCoordinates₂_chartPoint₂, chartDehomogenize₂_eq_eval₂_insertNth] at htwo
  exact htwo

end Nagata.Workers.W14

end
end

section

/-! Actual gradients transported into a line restriction by the proved
polynomial coordinate automorphism. -/
noncomputable section
namespace Nagata.Workers.W14
open Module
open scoped BigOperators

 theorem coordinateLineRestriction_basisChange (b : Basis (Fin 3) ℂ (Fin 3 → ℂ))
    (Q : MvPolynomial (Fin 3) ℂ) :
    coordinateLineRestriction (Nagata.W01.basisPolynomialChange b Q) =
      MvPolynomial.eval₂ MvPolynomial.C
        (fun i => MvPolynomial.C (b 0 i) * MvPolynomial.X 0 +
          MvPolynomial.C (b 1 i) * MvPolynomial.X 1) Q := by
  have h : coordinateLineRestriction.comp (Nagata.W01.basisPolynomialChange b).toRingHom =
      MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => MvPolynomial.C (b 0 i) * MvPolynomial.X 0 +
          MvPolynomial.C (b 1 i) * MvPolynomial.X 1) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [coordinateLineRestriction, Nagata.W01.basisPolynomialChange_eq_eval₂]
    · intro i
      simp [Nagata.W01.basisPolynomialChange_X, coordinateLineRestriction,
        Fin.sum_univ_succ]
  exact RingHom.congr_fun h Q

 theorem basis_line_partial_zero_of_singular (b : Basis (Fin 3) ℂ (Fin 3 → ℂ))
    (Q : MvPolynomial (Fin 3) ℂ)
    (hsing : ∀ i, MvPolynomial.eval (b 0) (MvPolynomial.pderiv i Q) = 0) :
    MvPolynomial.eval ![1,0] (MvPolynomial.pderiv 1
      (coordinateLineRestriction (Nagata.W01.basisPolynomialChange b Q))) = 0 := by
  rw [coordinateLineRestriction_basisChange]
  apply eval_pderiv_substitution_eq_zero_of_singular
  intro i
  simpa using hsing i

end Nagata.Workers.W14

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_DividedFamilies
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
attribute [-simp] _root_.OAI.Nagata.Workers.W17.affineCoordinateMotion_eval
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Divided analytic families, moving centres, and specialization jets; Local graph representation of inverse normal charts
-/

section

noncomputable section
namespace Nagata.Workers.W28
open scoped BigOperators

theorem normalFamilyArgument_analyticAt (z : ℂ × ComplexPlane) :
    AnalyticAt ℂ normalFamilyArgument z := by
  have hs := (ContinuousLinearMap.fst ℂ ℂ ComplexPlane).analyticAt z
  have hq := (ContinuousLinearMap.snd ℂ ℂ ComplexPlane).analyticAt z
  have hu := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt z.2).comp hq
  have hw := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt z.2).comp hq
  exact hu.prod (hs.mul hw)

/-- Joint holomorphy of the actual divided normal family follows from actual
holomorphy of the inverse chart at its argument. -/
theorem dividedAnalyticFamily_analyticAt
    (I : Finset ℕ) (j : ℕ → ℕ) (R : ℕ → MvPolynomial (Fin 2) ℂ)
    (u : ℕ) (κ : ComplexPlane → ComplexPlane) (z : ℂ × ComplexPlane)
    (hκ : AnalyticAt ℂ κ (normalFamilyArgument z)) :
    AnalyticAt ℂ (dividedAnalyticFamily I j R u κ) z := by
  have hs := (ContinuousLinearMap.fst ℂ ℂ ComplexPlane).analyticAt z
  have hq := (ContinuousLinearMap.snd ℂ ℂ ComplexPlane).analyticAt z
  have hw := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt z.2).comp hq
  have hc := hκ.comp (normalFamilyArgument_analyticAt z)
  apply I.analyticAt_fun_sum
  intro α hα
  exact ((hs.pow (α + j α - u)).mul (hw.pow (j α))).mul
    ((planePolynomialEval_analyticAt (R α) (κ (normalFamilyArgument z))).comp (f := κ ∘ normalFamilyArgument) hc)

/-- Exact scalar factorization of the original G-adic family in normal coordinates. -/
theorem originalFamily_eq_power_mul_divided
    (I : Finset ℕ) (j : ℕ → ℕ) (R : ℕ → MvPolynomial (Fin 2) ℂ)
    (u : ℕ) (hmin : ∀ α ∈ I, u ≤ α + j α)
    (G : MvPolynomial (Fin 2) ℂ) (κ : ComplexPlane → ComplexPlane)
    (z : ℂ × ComplexPlane)
    (hG : planePolynomialEval G (κ (normalFamilyArgument z)) = z.1 * z.2.2) :
    (∑ α ∈ I, z.1 ^ α * planePolynomialEval G (κ (normalFamilyArgument z)) ^ j α *
      planePolynomialEval (R α) (κ (normalFamilyArgument z))) =
      z.1 ^ u * dividedAnalyticFamily I j R u κ z := by
  classical
  unfold dividedAnalyticFamily
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α hα
  have hw : u + (α + j α - u) = α + j α := Nat.add_sub_of_le (hmin α hα)
  rw [hG, mul_pow]
  simp only [← mul_assoc, ← pow_add, hw]

/-- The actual central value is the initial normal polynomial with the
remainder polynomials restricted through the chart at normal coordinate zero. -/
theorem dividedAnalyticFamily_zero
    (I : Finset ℕ) (j : ℕ → ℕ) (R : ℕ → MvPolynomial (Fin 2) ℂ)
    (u : ℕ) (hmin : ∀ α ∈ I, u ≤ α + j α)
    (κ : ComplexPlane → ComplexPlane) (q : ComplexPlane) :
    dividedAnalyticFamily I j R u κ (0, q) =
      ∑ α ∈ I.filter (fun α => α + j α = u),
        q.2 ^ j α * planePolynomialEval (R α) (κ (q.1, 0)) := by
  classical
  unfold dividedAnalyticFamily
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro α hα
  by_cases heq : α + j α = u
  · simp [heq, normalFamilyArgument]
  · have hpos : 0 < α + j α - u := Nat.sub_pos_of_lt
      (lt_of_le_of_ne (hmin α hα) (Ne.symm heq))
    simp [heq, zero_pow (Nat.ne_of_gt hpos)]

end Nagata.Workers.W28

end
end

section

noncomputable section
namespace Nagata.Workers.W28
open scoped Topology

theorem dividedNormalCenter_zero (G : ComplexPlane → ℂ)
    (L : ComplexPlane →L[ℂ] ℂ) (p V : ComplexPlane) :
    dividedNormalCenter G L p V 0 = (p.1, L V) := by
  simp [dividedNormalCenter, dividedNormalCoordinate]

theorem dividedNormalCenter_continuousAt
    (G : ComplexPlane → ℂ) (L : ComplexPlane →L[ℂ] ℂ) (p V : ComplexPlane)
    (hG : HasFDerivAt G L p) (hp : G p = 0) :
    ContinuousAt (dividedNormalCenter G L p V) 0 := by
  have hn : ContinuousAt (dividedNormalCoordinate G L p V) 0 :=
    continuousAt_update_same.mpr (normal_equation_affine_velocity_limit G L p V hG hp)
  exact ((continuous_const.add (continuous_id.smul continuous_const)).fst.continuousAt).prodMk hn

/-- Away from zero the rescaled divided center is exactly the actual normal
chart image of the moving affine point. -/
theorem scale_dividedNormalCenter
    (G : MvPolynomial (Fin 2) ℂ) (L : ComplexPlane →L[ℂ] ℂ)
    (p V : ComplexPlane) (s : ℂ) (hs : s ≠ 0) :
    analyticNormalScale s (dividedNormalCenter (planePolynomialEval G) L p V s) =
      polynomialNormalCoordinates G (p + s • V) := by
  ext <;> simp [analyticNormalScale, dividedNormalCenter, dividedNormalCoordinate,
    polynomialNormalCoordinates, hs]

/-- The actual moving point is recovered by the inverse chart at the divided
normal center, wherever that moving point lies in the chart source. -/
theorem inverse_at_dividedNormalCenter
    (G : MvPolynomial (Fin 2) ℂ)
    (e : OpenPartialHomeomorph ComplexPlane ComplexPlane)
    (he : (e : ComplexPlane → ComplexPlane) = polynomialNormalCoordinates G)
    (L : ComplexPlane →L[ℂ] ℂ) (p V : ComplexPlane) (s : ℂ) (hs : s ≠ 0)
    (hsource : p + s • V ∈ e.source) :
    e.symm (analyticNormalScale s (dividedNormalCenter (planePolynomialEval G) L p V s)) =
      p + s • V := by
  rw [scale_dividedNormalCenter G L p V s hs, ← he]
  exact e.left_inv hsource

end Nagata.Workers.W28

end
end

section

noncomputable section
namespace Nagata.Workers.W28
open scoped Topology

/-- Actual affine motions remain inside the chosen normal chart near zero,
and their rescaled center lies in the inverse chart's analytic neighborhood. -/
theorem eventually_divided_center_chart_conditions
    (G : MvPolynomial (Fin 2) ℂ)
    (e : OpenPartialHomeomorph ComplexPlane ComplexPlane)
    (he : (e : ComplexPlane → ComplexPlane) = polynomialNormalCoordinates G)
    (L : ComplexPlane →L[ℂ] ℂ) (p V : ComplexPlane)
    (hp : p ∈ e.source) (hi : AnalyticAt ℂ e.symm (e p)) :
    ∀ᶠ s : ℂ in 𝓝 0, s ≠ 0 →
      p + s • V ∈ e.source ∧
      analyticNormalScale s (dividedNormalCenter (planePolynomialEval G) L p V s) ∈ e.target ∧
      AnalyticAt ℂ e.symm
        (analyticNormalScale s (dividedNormalCenter (planePolynomialEval G) L p V s)) := by
  have hm : ContinuousAt (fun s : ℂ => p + s • V) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hs : ∀ᶠ s : ℂ in 𝓝 0, p + s • V ∈ e.source := by
    apply hm.preimage_mem_nhds
    simpa only [zero_smul, add_zero] using e.open_source.mem_nhds hp
  have hec : ContinuousAt e p := e.continuousAt hp
  have hm' : ContinuousAt (fun s : ℂ => e (p + s • V)) 0 := by
    have hh : ContinuousAt e (p + (0 : ℂ) • V) := by simpa using hec
    exact hh.comp (f := fun s : ℂ => p + s • V) hm
  have hinv : ∀ᶠ s : ℂ in 𝓝 0, AnalyticAt ℂ e.symm (e (p + s • V)) := by
    have hlocal : ∀ᶠ y in 𝓝 (e (p + (0 : ℂ) • V)), AnalyticAt ℂ e.symm y := by
      simpa only [zero_smul, add_zero] using hi.eventually_analyticAt
    exact hm'.tendsto.eventually hlocal
  filter_upwards [hs, hinv] with s hs hi hs0
  refine ⟨hs, ?_, ?_⟩
  · rw [scale_dividedNormalCenter G L p V s hs0, ← he]
    exact e.map_source hs
  · rwa [scale_dividedNormalCenter G L p V s hs0, ← he]

end Nagata.Workers.W28

end
end

section

noncomputable section
namespace Nagata.Workers.W28
open scoped Topology BigOperators

theorem eval_factoredPlaneFamily (I : Finset ℕ) (j : ℕ → ℕ)
    (R : ℕ → MvPolynomial (Fin 2) ℂ) (G : MvPolynomial (Fin 2) ℂ)
    (s : ℂ) (p : ComplexPlane) :
    planePolynomialEval (factoredPlaneFamily I j R G s) p =
      ∑ α ∈ I, s ^ α * planePolynomialEval G p ^ j α * planePolynomialEval (R α) p := by
  simp [factoredPlaneFamily, planePolynomialEval, mul_assoc]

/-- Actual polynomial multiplicity of the moving plane curve transfers to the
divided holomorphic family for every nonzero parameter. All chart conditions
are local statements about the actual inverse map at the actual point. -/
theorem factored_family_order_implies_divided_order
    (I : Finset ℕ) (j : ℕ → ℕ) (R : ℕ → MvPolynomial (Fin 2) ℂ)
    (u : ℕ) (hmin : ∀ α ∈ I, u ≤ α + j α)
    (G : MvPolynomial (Fin 2) ℂ)
    (e : OpenPartialHomeomorph ComplexPlane ComplexPlane)
    (he : (e : ComplexPlane → ComplexPlane) = polynomialNormalCoordinates G)
    (s : ℂ) (hs : s ≠ 0) (q : ComplexPlane) (m : ℕ)
    (htarget : analyticNormalScale s q ∈ e.target)
    (hei : AnalyticAt ℂ e.symm (analyticNormalScale s q))
    (hP : Nagata.AffineMultiplicity.orderAtLeast
      (fun i : Fin 2 => if i = 0 then (e.symm (analyticNormalScale s q)).1
        else (e.symm (analyticNormalScale s q)).2)
      m (factoredPlaneFamily I j R G s)) :
    HasAnalyticOrderAtLeast (𝕜 := ℂ)
      (fun x => dividedAnalyticFamily I j R u e.symm (s, x)) q m := by
  have h := polynomial_order_in_rescaled_inverse_chart
    (factoredPlaneFamily I j R G s) e s q m hei hP
  apply (Nagata.Workers.W17.analytic_order_const_mul_iff
    (fun x => dividedAnalyticFamily I j R u e.symm (s, x)) q m
    (s ^ u) (pow_ne_zero _ hs)).mp
  apply h.congr
  have ht : ∀ᶠ x in 𝓝 q, analyticNormalScale s x ∈ e.target :=
    (analyticNormalScale_analyticAt s q).continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds htarget)
  exact ht.mono fun x hx => by
    change planePolynomialEval (factoredPlaneFamily I j R G s)
      (e.symm (analyticNormalScale s x)) = _
    rw [eval_factoredPlaneFamily]
    apply originalFamily_eq_power_mul_divided I j R u hmin G e.symm (s, x)
    exact rescaled_inverse_normal_chart_equation G e he s x hx

end Nagata.Workers.W28

end
end

section

noncomputable section
namespace Nagata.Workers.W28
open scoped Topology BigOperators

/-- Local normal specialization for an actual finite polynomial family.
The hypotheses assert its original ordinary ideal-power multiplicities along
an affine motion. The conclusion asserts genuine central derivative jets;
no analytic jet hypothesis or derivative-continuity assumption is supplied. -/
theorem normal_specialization_central_jets
    (I : Finset ℕ) (j : ℕ → ℕ) (R : ℕ → MvPolynomial (Fin 2) ℂ)
    (u : ℕ) (hmin : ∀ α ∈ I, u ≤ α + j α)
    (G : MvPolynomial (Fin 2) ℂ)
    (e : OpenPartialHomeomorph ComplexPlane ComplexPlane)
    (he : (e : ComplexPlane → ComplexPlane) = polynomialNormalCoordinates G)
    (L : ComplexPlane →L[ℂ] ℂ) (p V : ComplexPlane)
    (hsource : p ∈ e.source) (hi : AnalyticAt ℂ e.symm (e p))
    (hG : HasFDerivAt (planePolynomialEval G) L p)
    (hp : planePolynomialEval G p = 0)
    (exceptional : Finset ℂ) (m : ℕ)
    (horders : ∀ᶠ s : ℂ in 𝓝 0, s ∉ exceptional →
      Nagata.AffineMultiplicity.orderAtLeast
        (fun i : Fin 2 => if i = 0 then (p + s • V).1 else (p + s • V).2)
        m (factoredPlaneFamily I j R G s)) :
    ∀ n < m, iteratedFDeriv ℂ n
      (fun q : ComplexPlane =>
        ∑ α ∈ I.filter (fun α => α + j α = u),
          q.2 ^ j α * planePolynomialEval (R α) (e.symm (q.1, 0)))
      (p.1, L V) = 0 := by
  classical
  let center := dividedNormalCenter (planePolynomialEval G) L p V
  let family : ℂ → ComplexPlane → ℂ := fun s q => dividedAnalyticFamily I j R u e.symm (s, q)
  have hc : ContinuousAt center 0 := dividedNormalCenter_continuousAt _ L p V hG hp
  have hc0 : center 0 = (p.1, L V) := dividedNormalCenter_zero _ L p V
  have harg : normalFamilyArgument (0, center 0) = e p := by
    rw [hc0, he]
    simp [normalFamilyArgument, polynomialNormalCoordinates, hp]
  have hf : AnalyticAt ℂ (Function.uncurry family) (0, center 0) := by
    apply dividedAnalyticFamily_analyticAt
    rwa [harg]
  have hchart := eventually_divided_center_chart_conditions G e he L p V hsource hi
  have hjets : ∀ᶠ s : ℂ in 𝓝 0, s ∉ insert 0 exceptional → ∀ n < m,
      iteratedFDeriv ℂ n (family s) (center s) = 0 := by
    filter_upwards [hchart, horders] with s hs ho hex
    have hs0 : s ≠ 0 := fun hz => hex (hz ▸ Finset.mem_insert_self _ _)
    have hexc : s ∉ exceptional := fun h => hex (Finset.mem_insert_of_mem h)
    obtain ⟨hsour, htar, hainv⟩ := hs hs0
    have hpoint := inverse_at_dividedNormalCenter G e he L p V s hs0 hsour
    have hord : Nagata.AffineMultiplicity.orderAtLeast
        (fun i : Fin 2 => if i = 0 then (e.symm (analyticNormalScale s (center s))).1
          else (e.symm (analyticNormalScale s (center s))).2)
        m (factoredPlaneFamily I j R G s) := by
      simpa only [center, hpoint] using ho hexc
    obtain ⟨P, hP, hz⟩ := factored_family_order_implies_divided_order
      I j R u hmin G e he s hs0 (center s) m htar hainv hord
    exact Nagata.W19.total_taylor_vanishing_of_powerSeries hP m hz
  have hlim := Nagata.Workers.W17.analytic_local_cofinite_moving_derivative_jets
    family center 0 (insert 0 exceptional) m hf hc hjets
  intro n hn
  have hh := hlim n hn
  simp only [family, hc0] at hh
  simpa only [dividedAnalyticFamily_zero I j R u hmin] using hh

end Nagata.Workers.W28

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_GraphOrder
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Nested, parametric, and line order along normal graphs
-/

section

noncomputable section
namespace Nagata.Workers.W28
open scoped Topology BigOperators

/-- The selected central expression is an actual analytic function near any
zero-normal point where the inverse chart is analytic. -/
theorem central_expression_analyticAt
    (I : Finset ℕ) (j : ℕ → ℕ) (R : ℕ → MvPolynomial (Fin 2) ℂ) (u : ℕ)
    (κ : ComplexPlane → ComplexPlane) (ξ c : ℂ)
    (hκ : AnalyticAt ℂ κ (ξ, 0)) :
    AnalyticAt ℂ
      (fun q : ComplexPlane => ∑ α ∈ I.filter (fun α => α + j α = u),
        q.2 ^ j α * planePolynomialEval (R α) (κ (q.1, 0))) (ξ, c) := by
  have hf := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (ξ, c)
  have hw := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (ξ, c)
  have harg : AnalyticAt ℂ (fun q : ComplexPlane => (q.1, (0 : ℂ))) (ξ, c) :=
    hf.prod analyticAt_const
  have hc := hκ.comp (f := fun q : ComplexPlane => (q.1, (0 : ℂ))) harg
  apply Finset.analyticAt_fun_sum
  intro α hα
  have hr : AnalyticAt ℂ (fun q : ComplexPlane => planePolynomialEval (R α) (κ (q.1, 0))) (ξ, c) :=
    AnalyticAt.comp (g := planePolynomialEval (R α))
      (f := fun q : ComplexPlane => κ (q.1, 0))
      (planePolynomialEval_analyticAt (R α) (κ (ξ, 0))) hc
  exact (hw.pow (j α)).mul hr

end Nagata.Workers.W28

end
end

section

noncomputable section
namespace Nagata.Workers.W28
open scoped Topology BigOperators

/-- An actual curve parametrization on G=0 agrees locally with the zero-normal
slice of the normal chart. No inverse for the tangential parametrization is used. -/
theorem inverse_normal_chart_eq_parametric_curve
    (G : MvPolynomial (Fin 2) ℂ)
    (e : OpenPartialHomeomorph ComplexPlane ComplexPlane)
    (he : (e : ComplexPlane → ComplexPlane) = polynomialNormalCoordinates G)
    (p : ℂ → ComplexPlane) (z₀ : ℂ) (hp : ContinuousAt p z₀)
    (hsource : p z₀ ∈ e.source)
    (hG : ∀ᶠ z in 𝓝 z₀, planePolynomialEval G (p z) = 0) :
    ∀ᶠ z in 𝓝 z₀, e.symm ((p z).1, 0) = p z := by
  have hs : ∀ᶠ z in 𝓝 z₀, p z ∈ e.source :=
    hp.preimage_mem_nhds (e.open_source.mem_nhds hsource)
  filter_upwards [hs, hG] with z hz hg
  have hh := e.left_inv hz
  simpa only [he, polynomialNormalCoordinates, hg] using hh

theorem curveNormalParameter_analyticAt
    (p : ℂ → ComplexPlane) (a : ℂ → ℂ) (k : ℕ) (z₀ w₀ : ℂ)
    (hp : AnalyticAt ℂ p z₀) (ha : AnalyticAt ℂ a z₀) (ha0 : a z₀ ≠ 0) :
    AnalyticAt ℂ (curveNormalParameter p a k) (z₀, w₀) := by
  have hf := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (z₀, w₀)
  have hw := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (z₀, w₀)
  have hpc := hp.comp (f := Prod.fst) hf
  have ht := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (p z₀)).comp (f := fun q : ComplexPlane => p q.1) hpc
  have hac := ha.comp (f := Prod.fst) hf
  exact ht.prod (hw.div (hac.pow k) (pow_ne_zero k ha0))

/-- Actual central normal order pulls back along an analytic curve and is
preserved by multiplication with the actual homogeneous frame factor a(z)^d. -/
theorem parametric_frame_order_of_central_order
    (I : Finset ℕ) (j : ℕ → ℕ) (R : ℕ → MvPolynomial (Fin 2) ℂ)
    (G : MvPolynomial (Fin 2) ℂ)
    (e : OpenPartialHomeomorph ComplexPlane ComplexPlane)
    (he : (e : ComplexPlane → ComplexPlane) = polynomialNormalCoordinates G)
    (p : ℂ → ComplexPlane) (a : ℂ → ℂ) (d k : ℕ) (z₀ w₀ : ℂ)
    (hp : AnalyticAt ℂ p z₀) (ha : AnalyticAt ℂ a z₀) (ha0 : a z₀ ≠ 0)
    (hsource : p z₀ ∈ e.source)
    (hG : ∀ᶠ z in 𝓝 z₀, planePolynomialEval G (p z) = 0)
    (m : ℕ)
    (horder : HasAnalyticOrderAtLeast (𝕜 := ℂ)
      (fun q : ComplexPlane => ∑ α ∈ I,
        q.2 ^ j α * planePolynomialEval (R α) (e.symm (q.1, 0)))
      ((p z₀).1, w₀ / a z₀ ^ k) m) :
    HasAnalyticOrderAtLeast (𝕜 := ℂ)
      (fun q : ComplexPlane => a q.1 ^ d * ∑ α ∈ I,
        (q.2 / a q.1 ^ k) ^ j α * planePolynomialEval (R α) (p q.1)) (z₀, w₀) m := by
  have hc := horder.comp (f := curveNormalParameter p a k) (curveNormalParameter_analyticAt p a k z₀ w₀ hp ha ha0)
  have hg := inverse_normal_chart_eq_parametric_curve G e he p z₀ hp.continuousAt hsource hG
  have hf := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (z₀, w₀)
  have hge := hf.continuousAt.tendsto.eventually hg
  have hlocal : HasAnalyticOrderAtLeast (𝕜 := ℂ)
      (fun q : ComplexPlane => ∑ α ∈ I,
        (q.2 / a q.1 ^ k) ^ j α * planePolynomialEval (R α) (p q.1)) (z₀, w₀) m := by
    apply hc.congr
    exact hge.mono fun q hq => by
      change e.symm ((p q.1).1, 0) = p q.1 at hq
      simp only [Function.comp_apply, curveNormalParameter, hq]
  exact Nagata.VariableUnitOrder.analytic_order_mul_left
    ((ha.comp (f := Prod.fst) hf).pow d) hlocal

end Nagata.Workers.W28

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_TorusCharts
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
attribute [-simp] _root_.OAI.Nagata.W06.TorusConfiguration.actualMarkedVector_left _root_.OAI.Nagata.W06.TorusConfiguration.actualMarkedVector_right _root_.OAI.Nagata.W06.TorusConfiguration.coverTuple_left _root_.OAI.Nagata.W06.TorusConfiguration.coverTuple_right _root_.OAI.Nagata.W06.TorusConfiguration.embeddedConfiguration_apply _root_.OAI.Nagata.W06.TorusConfiguration.fibreCoordinateEquiv_apply _root_.OAI.Nagata.W06.TorusConfiguration.rayPoint_zero _root_.OAI.Nagata.W06.TorusConfiguration.torusTuple_left _root_.OAI.Nagata.W06.TorusConfiguration.torusTuple_right _root_.OAI.Nagata.W07.cubicTorusMap_mk _root_.OAI.Nagata.W08.quotientSectionOfAutomorphic_apply _root_.OAI.Nagata.W08.quotientSectionOfEquivariant_apply _root_.OAI.Nagata.Workers.W05.chartPoint_identity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Common charts and compactness of the multiplicative torus; Local charts and chart coverage of the multiplicative torus; Holomorphic fibre charts of multiplier line bundles; Connectedness of the multiplicative torus
-/

section

/-! Fixed chart bounds in §3: genuine complex exponential and logarithmic
period lattice. Quotient and marked-point bridges are proved from these bounds. -/
namespace Nagata.Workers.W05
open Filter
open scoped Topology

/-- The distance to every integer is at least the smaller endpoint distance. -/
theorem integer_gap_lower {a δ : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hδa : δ ≤ a) (hδ1 : δ ≤ 1 - a) (k : ℤ) : δ ≤ |(k : ℝ) - a| := by
  by_cases hk : k ≤ 0
  · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast hk
    rw [abs_of_nonpos (by linarith : (k : ℝ) - a ≤ 0)]
    linarith
  · have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    rw [abs_of_nonneg (by linarith : 0 ≤ (k : ℝ) - a)]
    linarith

/-- A disk point cannot represent a marked point when the endpoint gap dominates its radius. -/
theorem torusChart_avoids_mark {τ R δ x0 xi : ℝ} (hτ : 0 < τ)
    (ha0 : 0 < x0 - xi) (ha1 : x0 - xi < 1)
    (hδa : δ ≤ x0 - xi) (hδ1 : δ ≤ 1 - (x0 - xi))
    (hmargin : R < δ * |Real.log τ|) {x : ℂ} (hx : ‖x‖ < R) :
    torusChart τ hτ x0 x ≠
      Nagata.W21.torusPointMk (positivePeriod τ hτ) (rayPoint τ xi) := by
  intro hq
  have horbit : Nagata.W21.torusOrbitSetoid (positivePeriod τ hτ)
      (chartPoint τ x0 x) (rayPoint τ xi) := Quotient.exact hq
  obtain ⟨a, ha⟩ := (Nagata.W21.torusOrbitSetoid_iff_coe _ _ _).mp horbit
  have hexp : Complex.exp ((xi * Real.log τ : ℝ) : ℂ) =
      (τ : ℂ) ^ a * Complex.exp (((x0 * Real.log τ : ℝ) : ℂ) + x) := by
    simpa only [chartPoint, positivePeriod, rayPoint, Units.val_mk0, Complex.exp_add] using ha
  obtain ⟨b, hb⟩ := exp_orbit_lattice hτ
    (((x0 * Real.log τ : ℝ) : ℂ) + x) ((xi * Real.log τ : ℝ) : ℂ) a hexp
  have hre : xi * Real.log τ - (x0 * Real.log τ + x.re) = (a : ℝ) * Real.log τ := by
    simpa using congrArg Complex.re hb
  have hxre : x.re = ((-a : ℤ) - (x0 - xi)) * Real.log τ := by
    push_cast
    nlinarith [hre]
  have hgap := integer_gap_lower ha0 ha1 hδa hδ1 (-a)
  have habs : δ * |Real.log τ| ≤ |x.re| := by
    rw [hxre, abs_mul]
    exact mul_le_mul_of_nonneg_right hgap (abs_nonneg _)
  have hsmall := (Complex.abs_re_le_norm x).trans_lt hx
  linarith

theorem markedGap_pos (x0 : ℝ) (xi : Fin 9 → ℝ)
    (h : ∀ i, 0 < x0 - xi i ∧ x0 - xi i < 1) : 0 < markedGap x0 xi := by
  classical
  have hmem := Finset.min'_mem (markedGapValues x0 xi) (markedGapValues_nonempty x0 xi)
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
  change 0 < (markedGapValues x0 xi).min' _
  rw [← hi]
  exact lt_min (h i).1 (by linarith [(h i).2])

theorem markedGap_le (x0 : ℝ) (xi : Fin 9 → ℝ) (i : Fin 9) :
    markedGap x0 xi ≤ x0 - xi i ∧ markedGap x0 xi ≤ 1 - (x0 - xi i) := by
  classical
  have hi : min (x0 - xi i) (1 - (x0 - xi i)) ∈ markedGapValues x0 xi :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hmin : markedGap x0 xi ≤ min (x0 - xi i) (1 - (x0 - xi i)) :=
    Finset.min'_le _ _ hi
  exact ⟨hmin.trans (min_le_left _ _), hmin.trans (min_le_right _ _)⟩

end Nagata.Workers.W05

end

section

namespace Nagata.Workers.W05

/-- The covering chart has exactly the source scalar tau^x0 exp x. -/
theorem chartPoint_eq_real_rpow {τ : ℝ} (hτ : 0 < τ) (x0 : ℝ) (x : ℂ) :
    (chartPoint τ x0 x : ℂ) = ((τ ^ x0 : ℝ) : ℂ) * Complex.exp x := by
  change (rayPoint τ x0 : ℂ) * Complex.exp x = _
  rw [rayPoint_eq_real_rpow hτ]

end Nagata.Workers.W05

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_Gluing
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Holomorphic local division and gluing on multiplier quotient bundles
-/

section

namespace Nagata.FiberCoordinateChange
open Nagata.Workers.W28

/-- Analyticity of the actual forward fibre coordinate map. -/
theorem fibreChart_analyticAt (P : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hP : AnalyticOnNhd ℂ P U) (hne : ∀ z ∈ U, P z ≠ 0)
    (x : ℂ × ℂ) (hx : x.1 ∈ U) :
    AnalyticAt ℂ (fibreChart P U hU hP hne) x := by
  have hf := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt x
  have hs := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt x
  exact hf.prod (((hP x.1 hx).comp hf).mul hs)

/-- Analyticity of the actual inverse fibre coordinate map. -/
theorem fibreChart_symm_analyticAt (P : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hP : AnalyticOnNhd ℂ P U) (hne : ∀ z ∈ U, P z ≠ 0)
    (x : ℂ × ℂ) (hx : x.1 ∈ U) :
    AnalyticAt ℂ (fibreChart P U hU hP hne).symm x := by
  have hf := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt x
  have hs := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt x
  exact hf.prod (hs.div ((hP x.1 hx).comp hf) (hne x.1 hx))

/-- Exactly the multiplicity-preserving transformation in `necessary-W`:
substitute w=P*v and divide the value frame by P^m. -/
theorem order_preserved_by_fibre_substitution
    (P : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hP : AnalyticOnNhd ℂ P U) (hne : ∀ z ∈ U, P z ≠ 0)
    (F : (ℂ × ℂ) → ℂ) (x : ℂ × ℂ) (hx : x.1 ∈ U) (m : ℕ) :
    HasAnalyticOrderAtLeast (𝕜 := ℂ)
      (fun y : ℂ × ℂ => (P y.1 ^ m)⁻¹ * F (y.1, P y.1 * y.2)) x m ↔
    HasAnalyticOrderAtLeast (𝕜 := ℂ) F (x.1, P x.1 * x.2) m := by
  have hbase := (hP x.1 hx).comp ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt x)
  have hunit := (hbase.pow m).inv (pow_ne_zero m (hne x.1 hx))
  have hunitne : (P x.1 ^ m)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero m (hne x.1 hx))
  have hunit' : AnalyticAt ℂ (fun y : ℂ × ℂ => (P y.1 ^ m)⁻¹) x := hunit
  apply (Nagata.VariableUnitOrder.analytic_order_unit_mul_iff
    (f := fun y : ℂ × ℂ => F (y.1, P y.1 * y.2)) m hunit' hunitne).trans
  exact analytic_order_comp_local_chart_iff (fibreChart P U hU hP hne) x hx
    (fibreChart_analyticAt P U hU hP hne x hx)
    (fibreChart_symm_analyticAt P U hU hP hne (x.1, P x.1 * x.2) hx) F m

end Nagata.FiberCoordinateChange

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_Multipliers
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Scalar normalization of automorphic multipliers; Low- and high-degree coefficient-space correspondence
-/

section

namespace Nagata.CoefficientSpaces

/-- Fixed-frame multiplier identity for the source coefficient twisted by the
marked divisor. Unlike the real exponent identities, this is an equality of
actual complex transition multipliers with integer powers. -/
theorem coefficient_multiplier_identity {L Q : ℂ} (hL : L ≠ 0) (d m j : ℤ) :
    L ^ (d - 3 * j) * Q ^ (j - m) =
      L ^ (d - 3 * m) * normalMinusMarkedMultiplier L Q ^ (m - j) := by
  have hLpow : L ^ (d - 3 * m) * (L ^ (3 : ℕ)) ^ (m - j) = L ^ (d - 3 * j) := by
    rw [← zpow_natCast L 3, ← zpow_mul, ← zpow_add₀ hL]
    congr 1
    ring
  have hQpow : (Q ^ (m - j))⁻¹ = Q ^ (j - m) := by
    rw [← zpow_neg]
    congr 1
    ring
  rw [normalMinusMarkedMultiplier, div_zpow, div_eq_mul_inv, ← mul_assoc, hLpow, hQpow]

/-- The low-index quotient has exactly the common coefficient multiplier. -/
theorem quotient_coefficient_multiplier {L Q : ℂ} (hL : L ≠ 0) (d m j : ℤ) :
    L ^ (d - 3 * j) / Q ^ (m - j) =
      L ^ (d - 3 * m) * normalMinusMarkedMultiplier L Q ^ (m - j) := by
  rw [div_eq_mul_inv, ← zpow_neg]
  have he : -(m - j) = j - m := by ring
  rw [he]
  exact coefficient_multiplier_identity hL d m j

end Nagata.CoefficientSpaces

end

section

namespace Nagata.CoefficientSpaces

/-- Actual low-index division constructs a coefficient in V_j, including all
marked points: the source section's ordinary vanishing order supplies extension. -/
theorem exists_low_coefficient {τ L Q : ℂ} (hτ : τ ≠ 0) (hL : L ≠ 0) (hQ : Q ≠ 0)
    (d m j : ℤ) (hj : j ≤ m)
    (P : Nagata.W08.automorphicSections τ 9 Q)
    (f : Nagata.W08.automorphicSections τ (3 * (d - 3 * j)) (L ^ (d - 3 * j)))
    (hP : AnalyticOnNhd ℂ P.val {z | z ≠ 0})
    (hf : AnalyticOnNhd ℂ f.val {z | z ≠ 0})
    (hzero : ∀ z ≠ 0, P.val z = 0 → deriv P.val z ≠ 0 ∧
      ((m - j).toNat : ℕ∞) ≤ analyticOrderAt f.val z) :
    ∃ g ∈ coefficientSpace τ L Q d m j P.val,
      ∀ z ≠ 0, f.val z = P.val z ^ (m - j).toNat * g z := by
  obtain ⟨G, hfactor⟩ := exists_automorphic_quotient hτ hQ f P hf hP (m - j).toNat hzero
  have he : ((m - j).toNat : ℤ) = m - j := Int.toNat_of_nonneg (sub_nonneg.mpr hj)
  have hdeg : 3 * (d - 3 * j) - ((m - j).toNat : ℤ) * 9 = 3 * (d - 3 * m) := by
    rw [he]
    ring
  have hgam : L ^ (d - 3 * j) / Q ^ (m - j).toNat =
      L ^ (d - 3 * m) * normalMinusMarkedMultiplier L Q ^ (m - j) := by
    rw [← zpow_natCast Q (m - j).toNat, he]
    exact quotient_coefficient_multiplier hL d m j
  refine ⟨G.val, ?_, hfactor⟩
  rw [coefficientSpace, ite_eq_left hj]
  simpa only [hdeg, hgam] using G.property

end Nagata.CoefficientSpaces

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_MarkedPoints
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Choice of nine distinct marked parameters avoiding integral displacements
-/

section

/-!
# Explicit nine marked parameters
-/

namespace Nagata.W06

/-- Exponents inside one open unit interval cannot differ by a nonzero integer. -/
theorem eq_of_sub_eq_integer {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 < y) (hy1 : y < 1) (k : ℤ) (hk : x - y = k) : x = y := by
  have hlo : (-1 : ℝ) < (k : ℝ) := by linarith
  have hhi : (k : ℝ) < 1 := by linarith
  have hklo : (-1 : ℤ) < k := by exact_mod_cast hlo
  have hkhi : k < (1 : ℤ) := by exact_mod_cast hhi
  have hk_nonneg : 0 ≤ k := by simpa using Int.add_one_le_iff.mpr hklo
  have hk_nonpos : k ≤ 0 := Int.lt_add_one_iff.mp hkhi
  have hkzero : k = 0 := le_antisymm hk_nonpos hk_nonneg
  rw [hkzero, Int.cast_zero] at hk
  linarith

end Nagata.W06

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_TorusConfigurations
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
attribute [-simp] _root_.OAI.Nagata.W06.TorusConfiguration.actualMarkedVector_left _root_.OAI.Nagata.W06.TorusConfiguration.actualMarkedVector_right _root_.OAI.Nagata.W06.TorusConfiguration.fibreCoordinateEquiv_apply _root_.OAI.Nagata.W06.TorusConfiguration.rayPoint_zero _root_.OAI.Nagata.W07.cubicTorusMap_mk _root_.OAI.Nagata.W08.quotientSectionOfAutomorphic_apply _root_.OAI.Nagata.W08.quotientSectionOfEquivariant_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Distinct embedded torus configurations and affine avoidance; Nonintegral differences of normalized marked parameters
-/

section

/-!
# The simultaneous nine-plus-q marked torus configuration
-/
noncomputable section
namespace Nagata.W06.TorusConfiguration
open Nagata.Workers.W05
open Nagata.W21
open Filter
open scoped Topology

/-- Distinct exponents inside (0,1) define distinct actual torus points. -/
theorem rayTorusPoint_injective_on_unit_interval {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) :
    Set.InjOn (fun s : ℝ => torusPointMk (positivePeriod τ hτ) (rayPoint τ s))
      (Set.Ioo 0 1) := by
  intro x hx y hy heq
  have horbit : torusOrbitSetoid (positivePeriod τ hτ) (rayPoint τ x) (rayPoint τ y) :=
    Quotient.exact heq
  obtain ⟨a, ha⟩ := (torusOrbitSetoid_iff_coe _ _ _).mp horbit
  have he : Complex.exp ((y * Real.log τ : ℝ) : ℂ) =
      (τ : ℂ) ^ a * Complex.exp ((x * Real.log τ : ℝ) : ℂ) := by
    simpa only [positivePeriod, rayPoint, Units.val_mk0] using ha
  obtain ⟨b, hb⟩ := exp_orbit_lattice hτ
    ((x * Real.log τ : ℝ) : ℂ) ((y * Real.log τ : ℝ) : ℂ) a he
  have hre : y * Real.log τ - x * Real.log τ = (a : ℝ) * Real.log τ := by
    simpa using congrArg Complex.re hb
  have hlog : Real.log τ ≠ 0 := ne_of_lt (Real.log_neg hτ hτ1)
  have hdiff : y - x = (a : ℝ) := by
    apply mul_right_cancel₀ hlog
    nlinarith [hre]
  exact (Nagata.W06.eq_of_sub_eq_integer hy.1 hy.2 hx.1 hx.2 a hdiff).symm

theorem torusTuple_eq_sum (τ : ℝ) (hτ : 0 < τ) (x0 : ℝ) (xi : Fin 9 → ℝ)
    {q : ℕ} (ξ : Fin q → ℂ) (t : Fin (9 + q)) :
    torusTuple τ hτ x0 xi ξ t =
      Sum.elim (fun i : Fin 9 => torusPointMk (positivePeriod τ hτ) (rayPoint τ (xi i)))
        (fun j : Fin q => torusChart τ hτ x0 (ξ j))
        ((finSumFinEquiv : Fin 9 ⊕ Fin q ≃ Fin (9 + q)).symm t) := by
  unfold torusTuple coverTuple
  cases (finSumFinEquiv : Fin 9 ⊕ Fin q ≃ Fin (9 + q)).symm t <;> rfl

/-- Pairwise distinctness of the complete source tuple, with every quantitative
common-chart bound explicit. No cubic embedding is assumed in this theorem. -/
theorem torusTuple_injective {τ R : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1)
    (xi : Fin 9 → ℝ) (hxi : Function.Injective xi)
    (hxi_bounds : ∀ i, 0 < xi i ∧ xi i < 1 / 2)
    (hR : 0 < R) (hRpi : R < Real.pi / 2) (hlog : 2 * R < |Real.log τ|)
    (hmargin : R < markedGap (1 / 2) xi * |Real.log τ|)
    {q : ℕ} (ξ : Fin q → ℂ) (hξ : Function.Injective ξ) (hξR : ∀ j, ‖ξ j‖ < R) :
    Function.Injective (torusTuple τ hτ (1 / 2) xi ξ) := by
  have hfixed : Function.Injective (fun i : Fin 9 =>
      torusPointMk (positivePeriod τ hτ) (rayPoint τ (xi i))) := by
    intro i j hij
    apply hxi
    exact rayTorusPoint_injective_on_unit_interval hτ hτ1
      ⟨(hxi_bounds i).1, by linarith [(hxi_bounds i).2]⟩
      ⟨(hxi_bounds j).1, by linarith [(hxi_bounds j).2]⟩ hij
  have hmoving : Function.Injective (fun j : Fin q => torusChart τ hτ (1 / 2) (ξ j)) := by
    intro i j hij
    exact hξ (torusChart_injective_on_disk hτ hR hRpi hlog (1 / 2) (hξR i) (hξR j) hij)
  have hcross : ∀ i : Fin 9, ∀ j : Fin q,
      torusChart τ hτ (1 / 2) (ξ j) ≠
        torusPointMk (positivePeriod τ hτ) (rayPoint τ (xi i)) := by
    intro i j
    have hb := hxi_bounds i
    exact torusChart_avoids_mark hτ (by linarith) (by linarith)
      (markedGap_le (1 / 2) xi i).1 (markedGap_le (1 / 2) xi i).2 hmargin (hξR j)
  have hsum : Function.Injective (Sum.elim
      (fun i : Fin 9 => torusPointMk (positivePeriod τ hτ) (rayPoint τ (xi i)))
      (fun j : Fin q => torusChart τ hτ (1 / 2) (ξ j))) := by
    intro a b hab
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl (hfixed hab)
      | inr j => exact False.elim (hcross i j hab.symm)
    | inr i =>
      cases b with
      | inl j => exact False.elim (hcross j i hab)
      | inr j => exact congrArg Sum.inr (hmoving hab)
  intro a b hab
  apply (finSumFinEquiv : Fin 9 ⊕ Fin q ≃ Fin (9 + q)).symm.injective
  apply hsum
  simpa only [torusTuple_eq_sum] using hab

end Nagata.W06.TorusConfiguration

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_QuotientSections
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Sections on the torus quotient and holomorphic chart equivalences; Holomorphic division producing quotient sections; Finite lists of quotient sections and their fibre values
-/

section

namespace Nagata.CoefficientSpaces

/-- The actual low coefficient extension without redundant analytic assumptions. -/
theorem exists_low_holomorphic_coefficient {τ L Q : ℂ}
    (hτ : τ ≠ 0) (hL : L ≠ 0) (hQ : Q ≠ 0)
    (d m j : ℤ) (hj : j ≤ m)
    (P : Nagata.W08.automorphicSections τ 9 Q)
    (f : Nagata.W08.automorphicSections τ (3 * (d - 3 * j)) (L ^ (d - 3 * j)))
    (hzero : ∀ z ≠ 0, P.val z = 0 → deriv P.val z ≠ 0 ∧
      ((m - j).toNat : ℕ∞) ≤ analyticOrderAt f.val z) :
    ∃ g ∈ coefficientSpace τ L Q d m j P.val,
      ∀ z ≠ 0, f.val z = P.val z ^ (m - j).toNat * g z :=
  exists_low_coefficient hτ hL hQ d m j hj P f
    (Nagata.W08.automorphicSection_analyticOnNhd P)
    (Nagata.W08.automorphicSection_analyticOnNhd f) hzero

end Nagata.CoefficientSpaces

end

section

/-!
Discharge the chart-cover prerequisite for every actual source period `0<τ<1`.
This yields the unconditional source-period correspondence between genuine
holomorphic multiplier functions and actual chart-holomorphic quotient sections.
-/
noncomputable section
namespace Nagata.W08

open Nagata.W21 Nagata.Workers.W05

/-- The source's actual unit-valued positive period has norm less than one. -/
theorem positivePeriod_norm_lt_one {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1) :
    ‖((positivePeriod τ hτ : ℂˣ) : ℂ)‖ < 1 := by
  change ‖(τ : ℂ)‖ < 1
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ] using hτone

end Nagata.W08

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_ThetaProducts
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Analytic theta products, zeros, and marked products
-/

section

/-! The actual finite product of shifted theta factors used for the marked divisor. -/
namespace Nagata.W21
open scoped BigOperators

theorem markedThetaProduct_eq_zero_iff {ι : Type*} [Fintype ι]
    {τ : ℂ} {a : ι → ℂ} {z : ℂ} (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0)
    (ha : ∀ i, a i ≠ 0) (hz : z ≠ 0) :
    markedThetaProduct τ a z = 0 ↔ ∃ i, ∃ k : ℤ, z = a i * τ ^ k := by
  classical
  simp only [markedThetaProduct, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
    thetaProduct_scaled_eq_zero_iff hτ hτ0 (ha _) hz]

/-- An elementary finite-product simple-zero theorem used below. -/
theorem finiteProduct_zero_has_nonzero_deriv {ι : Type*} [Fintype ι]
    (f : ι → ℂ → ℂ) (z : ℂ) (hf : ∀ i, DifferentiableAt ℂ (f i) z)
    (i : ι) (hi : f i z = 0) (hdi : deriv (f i) z ≠ 0)
    (hother : ∀ j, j ≠ i → f j z ≠ 0) :
    deriv (fun w ↦ ∏ j, f j w) z ≠ 0 := by
  classical
  let g : ℂ → ℂ := fun w ↦ ∏ j ∈ Finset.univ.erase i, f j w
  have hg : DifferentiableAt ℂ g z :=
    DifferentiableAt.fun_finsetProd fun j _ ↦ hf j
  have hgz : g z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj ↦
    hother j (Finset.mem_erase.mp hj).1
  have heq : (fun w ↦ ∏ j, f j w) = (fun w ↦ f i w * g w) := by
    funext w
    exact (Finset.mul_prod_erase Finset.univ (fun j ↦ f j w) (Finset.mem_univ i)).symm
  rw [heq, deriv_fun_mul (hf i) hg, hi, zero_mul, add_zero]
  exact mul_ne_zero hdi hgz

/-- Distinct marked period orbits imply that no two shifted theta factors vanish
at the same point. -/
theorem markedThetaFactors_unique_zero {ι : Type*} {τ : ℂ} {a : ι → ℂ}
    (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (ha : ∀ i, a i ≠ 0)
    (hdisjoint : Pairwise (fun i j ↦ ∀ k : ℤ, a i ≠ a j * τ ^ k))
    {z : ℂ} (hz : z ≠ 0) {i j : ι} (hij : i ≠ j)
    (hi : thetaProduct τ (z / a i) = 0) : thetaProduct τ (z / a j) ≠ 0 := by
  intro hj
  obtain ⟨k, hk⟩ := (thetaProduct_scaled_eq_zero_iff hτ hτ0 (ha i) hz).mp hi
  obtain ⟨l, hl⟩ := (thetaProduct_scaled_eq_zero_iff hτ hτ0 (ha j) hz).mp hj
  apply hdisjoint hij (l - k)
  apply mul_right_cancel₀ (zpow_ne_zero k hτ0)
  rw [← hk, mul_assoc, ← zpow_add₀ hτ0, sub_add_cancel, ← hl]

/-- The marked product has simple zeros when the marks represent distinct
points in the period quotient. -/
theorem markedThetaProduct_zero_has_nonzero_deriv {ι : Type*} [Fintype ι]
    {τ : ℂ} {a : ι → ℂ} (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0)
    (ha : ∀ i, a i ≠ 0)
    (hdisjoint : Pairwise (fun i j ↦ ∀ k : ℤ, a i ≠ a j * τ ^ k))
    {z : ℂ} (hz : z ≠ 0) (hzero : markedThetaProduct τ a z = 0) :
    deriv (markedThetaProduct τ a) z ≠ 0 := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hzero
  exact finiteProduct_zero_has_nonzero_deriv (fun j w ↦ thetaProduct τ (w / a j)) z
    (fun j ↦ thetaProduct_scaled_differentiableAt hτ (ha j) hz) i hi
    (thetaProduct_scaled_zero_has_nonzero_deriv hτ hτ0 (ha i) hz hi)
    (fun j hj ↦ markedThetaFactors_unique_zero hτ hτ0 ha hdisjoint hz hj.symm hi)

end Nagata.W21

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_ThetaSections
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace _root_.OAI.Nagata.Workers.W25.incidenceIndex_countable
attribute [-simp] _root_.OAI.Nagata.W06.TorusConfiguration.sourceCoordinateSections_val _root_.OAI.Nagata.W07.cubicTorusMap_mk _root_.OAI.Nagata.W07.mem_sectionEval_ker _root_.OAI.Nagata.W07.mem_sectionTwoEval_ker _root_.OAI.Nagata.W07.pointThetaMultiply_apply _root_.OAI.Nagata.W07.sectionDeriv_apply _root_.OAI.Nagata.W07.sectionEval_apply _root_.OAI.Nagata.W09.laurentCoefficientMap_apply _root_.OAI.Nagata.W09.normalizedSourceThetaSection_apply _root_.OAI.Nagata.W19.degreeZeroConstantBasis_apply _root_.OAI.Nagata.Workers.W10.centeredThetaSectionBasis_apply _root_.OAI.Nagata.Workers.W10.highCoefficientMap_apply _root_.OAI.Nagata.Workers.W10.normalizedConstantSection_apply _root_.OAI.Nagata.Workers.W10.thetaSectionBasisAtLower_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Normalized and marked theta sections of cubic divisors
-/

section

/-! Three nonzero complex marks with prescribed product and distinct period
orbits. Countable avoidance is applied to genuine univariate polynomials. -/
noncomputable section
namespace Nagata.W08

theorem exists_complex_nonroot {ι : Type*} [Countable ι]
    (p : ι → Polynomial ℂ) (hp : ∀ i, p i ≠ 0) :
    ∃ b : ℂ, ∀ i, (p i).eval b ≠ 0 := by
  let : Uncountable ℂ := Cardinal.aleph0_lt_mk_iff.mp (by
    rw [Cardinal.mk_complex]
    exact Cardinal.cantor Cardinal.aleph0)
  let B : Set ℂ := ⋃ i, {b | (p i).IsRoot b}
  have hB : B.Countable := Set.countable_iUnion fun i =>
    (Polynomial.finite_setOfPred_isRoot (hp i)).countable
  have hex : ∃ b : ℂ, b ∉ B := by
    by_contra h
    have hu : B = Set.univ := Set.eq_univ_of_forall fun b =>
      Classical.not_not.mp (fun hb => h ⟨b, hb⟩)
    exact Set.not_countable_univ (hu ▸ hB)
  obtain ⟨b, hb⟩ := hex
  exact ⟨b, fun i hi => hb (Set.mem_iUnion.mpr ⟨i, hi⟩)⟩

open Polynomial in
theorem exists_cubic_second_mark {τ a γ : ℂ} (hτ : τ ≠ 0) (ha : a ≠ 0) :
    ∃ b : ℂ, b ≠ 0 ∧
      (∀ k : ℤ, b ≠ a * τ ^ k) ∧
      (∀ k : ℤ, a ^ 2 * b * τ ^ k + γ ≠ 0) ∧
      (∀ k : ℤ, a * b ^ 2 * τ ^ k + γ ≠ 0) := by
  let p : Fin 4 × ℤ → Polynomial ℂ := fun i =>
    if i.1 = 0 then X else if i.1 = 1 then X - C (a * τ ^ i.2)
    else if i.1 = 2 then C (a ^ 2 * τ ^ i.2) * X + C γ
    else C (a * τ ^ i.2) * X ^ 2 + C γ
  have hp : ∀ i, p i ≠ 0 := by
    rintro ⟨j, k⟩ he
    fin_cases j
    · have hc := congrArg (fun q : Polynomial ℂ => q.coeff 1) he
      norm_num [p] at hc
    · have hc := congrArg (fun q : Polynomial ℂ => q.coeff 1) he
      norm_num [p] at hc
    · have hc := congrArg (fun q : Polynomial ℂ => q.coeff 1) he
      change (C (a ^ 2 * τ ^ k) * X + C γ).coeff 1 = (0 : Polynomial ℂ).coeff 1 at hc
      simp only [coeff_add, coeff_C_mul_X, coeff_C, coeff_zero] at hc
      norm_num [ha, zpow_ne_zero k hτ] at hc
    · have hc := congrArg (fun q : Polynomial ℂ => q.coeff 2) he
      change (C (a * τ ^ k) * X ^ 2 + C γ).coeff 2 = (0 : Polynomial ℂ).coeff 2 at hc
      simp only [coeff_add, coeff_C_mul_X_pow, coeff_C, coeff_zero] at hc
      norm_num [ha, zpow_ne_zero k hτ] at hc
  obtain ⟨b, hb⟩ := exists_complex_nonroot p hp
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · simpa [p] using hb (0, 0)
  · intro k
    simpa [p, sub_ne_zero] using hb (1, k)
  · intro k
    simpa [p, mul_assoc, mul_left_comm, mul_comm] using hb (2, k)
  · intro k
    simpa [p, mul_assoc, mul_left_comm, mul_comm] using hb (3, k)

end Nagata.W08

end
end

section

/-! A prescribed nonzero mark extends to three distinct multiplicative-torus
orbits with the exact degree-three section multiplier. -/
noncomputable section
namespace Nagata.W08

theorem orbit_avoidance_symm {τ x y : ℂ} (hτ : τ ≠ 0)
    (h : ∀ k : ℤ, x ≠ y * τ ^ k) : ∀ k : ℤ, y ≠ x * τ ^ k := by
  intro k he
  apply h (-k)
  rw [he, mul_assoc, ← zpow_add₀ hτ]
  simp

theorem exists_three_distinct_orbit_marks {τ a γ : ℂ}
    (hτ : τ ≠ 0) (ha : a ≠ 0) (hγ : γ ≠ 0) :
    ∃ m : Fin 3 → ℂ, m 0 = a ∧ (∀ i, m i ≠ 0) ∧
      Pairwise (fun i j => ∀ k : ℤ, m i ≠ m j * τ ^ k) ∧
      (∏ i, -m i) = γ := by
  obtain ⟨b, hb, hba, hlinear, hquadratic⟩ := exists_cubic_second_mark (γ := γ) hτ ha
  let c : ℂ := -γ / (a * b)
  have hc : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr hγ) (mul_ne_zero ha hb)
  have hca : ∀ k : ℤ, c ≠ a * τ ^ k := by
    intro k he
    have heq : -γ = (a * τ ^ k) * (a * b) :=
      (div_eq_iff (mul_ne_zero ha hb)).mp he
    apply hlinear k
    calc a ^ 2 * b * τ ^ k + γ = (a * τ ^ k) * (a * b) + γ := by ring
      _ = 0 := by rw [← heq]; ring
  have hcb : ∀ k : ℤ, c ≠ b * τ ^ k := by
    intro k he
    have heq : -γ = (b * τ ^ k) * (a * b) :=
      (div_eq_iff (mul_ne_zero ha hb)).mp he
    apply hquadratic k
    calc a * b ^ 2 * τ ^ k + γ = (b * τ ^ k) * (a * b) + γ := by ring
      _ = 0 := by rw [← heq]; ring
  have hab := orbit_avoidance_symm hτ hba
  have hac := orbit_avoidance_symm hτ hca
  have hbc := orbit_avoidance_symm hτ hcb
  refine ⟨![a, b, c], rfl, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · simp only [Fin.prod_univ_succ, Fin.prod_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ, mul_one]
    dsimp [c]
    field_simp [ha, hb]

end Nagata.W08

end
end

section

/-! Exact zero-set and derivative bridges for the actual marked theta section. -/
namespace Nagata.W08

open Nagata.W21 Filter Topology

/-- The marked section has precisely the marked period orbits as zeros on `ℂ*`. -/
theorem markedThetaSection_zero_iff {ι : Type*} [Fintype ι]
    {τ : ℂ} (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (a : ι → ℂ) (ha : ∀ i, a i ≠ 0)
    {z : ℂ} (hz : z ≠ 0) :
    (markedThetaSection hτ hτ0 a ha).val z = 0 ↔ ∃ i, ∃ k : ℤ, z = a i * τ ^ k := by
  rw [markedThetaSection_apply hτ hτ0 a ha hz]
  exact markedThetaProduct_eq_zero_iff hτ hτ0 ha hz

@[simp] theorem markedThetaSection_at_mark {ι : Type*} [Fintype ι]
    {τ : ℂ} (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (a : ι → ℂ) (ha : ∀ i, a i ≠ 0)
    (i : ι) : (markedThetaSection hτ hτ0 a ha).val (a i) = 0 :=
  (markedThetaSection_zero_iff hτ hτ0 a ha (ha i)).mpr ⟨i, 0, by simp⟩

/-- The forced zero value outside the genuine domain changes no derivative on `ℂ*`. -/
theorem markedThetaSection_deriv {ι : Type*} [Fintype ι]
    {τ : ℂ} (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (a : ι → ℂ) (ha : ∀ i, a i ≠ 0)
    {z : ℂ} (hz : z ≠ 0) :
    deriv (markedThetaSection hτ hτ0 a ha).val z = deriv (markedThetaProduct τ a) z := by
  apply Filter.EventuallyEq.deriv_eq
  exact normalizeAtZero_eventuallyEq (markedThetaProduct τ a) hz

/-- Distinct marked orbits give simple zeros of the actual section. -/
theorem markedThetaSection_zero_has_nonzero_deriv {ι : Type*} [Fintype ι]
    {τ : ℂ} (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (a : ι → ℂ) (ha : ∀ i, a i ≠ 0)
    (hdisjoint : Pairwise (fun i j ↦ ∀ k : ℤ, a i ≠ a j * τ ^ k))
    {z : ℂ} (hz : z ≠ 0) (hzero : (markedThetaSection hτ hτ0 a ha).val z = 0) :
    deriv (markedThetaSection hτ hτ0 a ha).val z ≠ 0 := by
  rw [markedThetaSection_deriv hτ hτ0 a ha hz]
  apply markedThetaProduct_zero_has_nonzero_deriv hτ hτ0 ha hdisjoint hz
  simpa only [markedThetaSection_apply hτ hτ0 a ha hz] using hzero

/-- A nonempty disjoint marked family gives a nonzero genuine section. -/
theorem markedThetaSection_ne_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    {τ : ℂ} (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (a : ι → ℂ) (ha : ∀ i, a i ≠ 0)
    (hdisjoint : Pairwise (fun i j ↦ ∀ k : ℤ, a i ≠ a j * τ ^ k)) :
    markedThetaSection hτ hτ0 a ha ≠ 0 := by
  classical
  intro hzero
  let i : ι := Classical.arbitrary ι
  have hd := markedThetaSection_zero_has_nonzero_deriv hτ hτ0 a ha hdisjoint (ha i)
    (markedThetaSection_at_mark hτ hτ0 a ha i)
  have hfun : (markedThetaSection hτ hτ0 a ha).val = (fun _ : ℂ ↦ 0) :=
    congrArg Subtype.val hzero
  apply hd
  rw [hfun, deriv_const]

end Nagata.W08

end

section

noncomputable section
namespace Nagata.W08

theorem exists_cubic_three_simple_zeros {τ γ a : ℂ}
    (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (hγ : γ ≠ 0) (ha : a ≠ 0) :
    ∃ (m : Fin 3 → ℂ) (s : automorphicSections τ 3 γ),
      m 0 = a ∧ (∀ i, m i ≠ 0) ∧
      Pairwise (fun i j => ∀ k : ℤ, m i ≠ m j * τ ^ k) ∧
      (∏ i, -m i) = γ ∧ s ≠ 0 ∧ s.val a = 0 ∧
      (∀ z : ℂ, z ≠ 0 → (s.val z = 0 ↔ ∃ i, ∃ k : ℤ, z = m i * τ ^ k)) ∧
      (∀ z : ℂ, z ≠ 0 → s.val z = 0 → deriv s.val z ≠ 0) := by
  obtain ⟨m, hm0, hm, hdisjoint, hprod⟩ := exists_three_distinct_orbit_marks hτ0 ha hγ
  let f := markedThetaSection hτ hτ0 m hm
  have hf : f.val ∈ automorphicSections τ 3 γ := by
    simpa only [Fintype.card_fin, Nat.cast_ofNat, hprod] using f.property
  let s : automorphicSections τ 3 γ := ⟨f.val, hf⟩
  have hs : s ≠ 0 := by
    intro he
    apply markedThetaSection_ne_zero hτ hτ0 m hm hdisjoint
    apply Subtype.ext
    exact congrArg (fun v : automorphicSections τ 3 γ => v.val) he
  refine ⟨m, s, hm0, hm, hdisjoint, hprod, hs, ?_, ?_, ?_⟩
  · rw [← hm0]
    exact markedThetaSection_at_mark hτ hτ0 m hm 0
  · intro z hz
    exact markedThetaSection_zero_iff hτ hτ0 m hm hz
  · intro z hz hzero
    exact markedThetaSection_zero_has_nonzero_deriv hτ hτ0 m hm hdisjoint hz hzero

theorem exists_cubic_three_simple_zeros_pos_real {τ : ℝ} {γ a : ℂ}
    (hτ : 0 < τ) (hτone : τ < 1) (hγ : γ ≠ 0) (ha : a ≠ 0) :
    ∃ (m : Fin 3 → ℂ) (s : automorphicSections (τ : ℂ) 3 γ),
      m 0 = a ∧ (∀ i, m i ≠ 0) ∧
      Pairwise (fun i j => ∀ k : ℤ, m i ≠ m j * (τ : ℂ) ^ k) ∧
      (∏ i, -m i) = γ ∧ s ≠ 0 ∧ s.val a = 0 ∧
      (∀ z : ℂ, z ≠ 0 → (s.val z = 0 ↔ ∃ i, ∃ k : ℤ, z = m i * (τ : ℂ) ^ k)) ∧
      (∀ z : ℂ, z ≠ 0 → s.val z = 0 → deriv s.val z ≠ 0) :=
  exists_cubic_three_simple_zeros (positivePeriod_norm_lt_one hτ hτone)
    (Complex.ofReal_ne_zero.mpr hτ.ne') hγ ha

end Nagata.W08

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_SectionDimensions
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Dimensions and lower-endpoint theta bases of section spaces
-/

section

/-! Exact positive-degree dimensions for genuine automorphic sections with
arbitrary nonzero multipliers, via the proved theta coefficient basis. -/
noncomputable section
open Module
namespace Nagata.Workers.W10
open Nagata.W08 Nagata.W09

theorem positiveSection_finite {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    (hC : ∀ (n : ℤ) (γ : ℂ), Function.Injective (laurentCoefficientMap (τ : ℂ) n γ))
    {n : ℤ} (hn : 0 < n) {γ : ℂ} (hγ : γ ≠ 0) :
    Module.Finite ℂ (automorphicSections (τ : ℂ) n γ) :=
  Module.Finite.of_basis (positiveSectionBasisFin hτ hτone hC hn hγ)

end Nagata.Workers.W10

end
end

section

noncomputable section
open Module
namespace Nagata.Workers.W10
open Nagata.W08

theorem automorphicSection_finite {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    {n : ℤ} (hn : 0 < n) {γ : ℂ} (hγ : γ ≠ 0) :
    Module.Finite ℂ (automorphicSections (τ : ℂ) n γ) :=
  positiveSection_finite hτ hτone (Nagata.W01.laurentCoefficientMap_injective (τ : ℂ)) hn hγ

theorem automorphicSection_finrank {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    {n : ℤ} (hn : 0 < n) {γ : ℂ} (hγ : γ ≠ 0) :
    Module.finrank ℂ (automorphicSections (τ : ℂ) n γ) = n.toNat :=
  positiveSection_finrank hτ hτone (Nagata.W01.laurentCoefficientMap_injective (τ : ℂ)) hn hγ

end Nagata.Workers.W10

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_CubicEvaluation
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
attribute [-simp] _root_.OAI.Nagata.W06.TorusConfiguration.sourceCoordinateSections_val _root_.OAI.Nagata.W07.cubicTorusMap_mk _root_.OAI.Nagata.W07.pointThetaMultiply_apply _root_.OAI.Nagata.W08.markedThetaSection_apply _root_.OAI.Nagata.W08.markedThetaSection_at_mark _root_.OAI.Nagata.W08.quotientSectionOfAutomorphic_apply _root_.OAI.Nagata.W08.thetaProductSection_apply _root_.OAI.Nagata.W08.thetaProductSection_at_mark _root_.OAI.Nagata.W09.laurentCoefficientMap_apply _root_.OAI.Nagata.W09.normalizedSourceThetaSection_apply _root_.OAI.Nagata.W19.degreeZeroConstantBasis_apply _root_.OAI.Nagata.Workers.W10.centeredThetaSectionBasis_apply _root_.OAI.Nagata.Workers.W10.highCoefficientMap_apply _root_.OAI.Nagata.Workers.W10.normalizedConstantSection_apply _root_.OAI.Nagata.Workers.W10.thetaSectionBasisAtLower_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Evaluation of cubic theta sections
-/

section

/-!
# Evaluation and first jets on genuine multiplier sections
-/

noncomputable section

namespace Nagata.W07

open Nagata.W08

/-- A one-dimensional simultaneous vanishing kernel allows independent values. -/
theorem cubic_twoEval_surjective (τ γ z w : ℂ)
    (h3 : Module.finrank ℂ (automorphicSections τ 3 γ) = 3)
    (hker : Module.finrank ℂ (LinearMap.ker (sectionTwoEval τ 3 γ z w)) = 1) :
    Function.Surjective (sectionTwoEval τ 3 γ z w) := by
  let : FiniteDimensional ℂ (automorphicSections τ 3 γ) :=
    FiniteDimensional.of_finrank_pos (by omega)
  apply linearMap_surjective_of_kernel_codimension
  simp [Module.finrank_prod, h3, hker]

theorem cubic_exists_section_separating (τ γ z w : ℂ)
    (h3 : Module.finrank ℂ (automorphicSections τ 3 γ) = 3)
    (hker : Module.finrank ℂ (LinearMap.ker (sectionTwoEval τ 3 γ z w)) = 1) :
    ∃ f : automorphicSections τ 3 γ, f.val z = 1 ∧ f.val w = 0 := by
  obtain ⟨f, hf⟩ := cubic_twoEval_surjective τ γ z w h3 hker (1, 0)
  exact ⟨f, Prod.mk.inj hf⟩

end Nagata.W07

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_ThetaEvaluation
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
attribute [-simp] _root_.OAI.Nagata.W06.TorusConfiguration.sourceCoordinateSections_val _root_.OAI.Nagata.W07.cubicTorusMap_mk _root_.OAI.Nagata.W09.laurentCoefficientMap_apply _root_.OAI.Nagata.W09.normalizedSourceThetaSection_apply _root_.OAI.Nagata.W19.degreeZeroConstantBasis_apply _root_.OAI.Nagata.Workers.W10.centeredThetaSectionBasis_apply _root_.OAI.Nagata.Workers.W10.highCoefficientMap_apply _root_.OAI.Nagata.Workers.W10.normalizedConstantSection_apply _root_.OAI.Nagata.Workers.W10.thetaSectionBasisAtLower_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Evaluation kernels and orbit jets of theta sections
-/

section

/-! Two distinct point conditions are handled by actual theta multiplication
followed by a second genuine evaluation kernel. The first theta factor is
nonzero at the second point by its proved exact orbit zero set. -/

noncomputable section

namespace Nagata.W07

open Nagata.W08

theorem twoPointThetaMultiply_injective {τ a : ℂ}
    (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (ha : a ≠ 0) (n : ℤ) (γ b : ℂ) :
    Function.Injective (twoPointThetaMultiply hτ hτ0 ha n γ b) :=
  (pointThetaMultiply_injective hτ hτ0 ha n γ 1).comp Subtype.val_injective

/-- Exact range identification for two inequivalent lifts on the actual torus. -/
theorem twoPointThetaMultiply_range_eq_twoEval_kernel {τ a b γ : ℂ}
    (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hγ : γ ≠ 0) (hab : ¬ ∃ k : ℤ, b = a * τ ^ k) (n : ℤ) :
    LinearMap.range (twoPointThetaMultiply hτ hτ0 ha n γ b) =
      LinearMap.ker (sectionTwoEval τ n γ a b) := by
  have hPb : (thetaProductSection hτ hτ0 ha).val b ≠ 0 := by
    intro hz
    exact hab ((thetaProductSection_zero_iff hτ hτ0 ha hb).mp hz)
  ext f
  constructor
  · rintro ⟨G, rfl⟩
    apply (mem_sectionTwoEval_ker τ n γ a b _).mpr
    constructor
    · change (thetaProductSection hτ hτ0 ha).val a ^ 1 * G.val.val a = 0
      simp
    · have hGb : G.val.val b = 0 := G.property
      change (thetaProductSection hτ hτ0 ha).val b ^ 1 * G.val.val b = 0
      rw [hGb, mul_zero]
  · intro hf
    obtain ⟨hfa, hfb⟩ := (mem_sectionTwoEval_ker τ n γ a b f).mp hf
    have hfrange : f ∈ LinearMap.range (pointThetaMultiply hτ hτ0 ha n γ 1) := by
      rw [pointThetaMultiply_range_eq_eval_kernel hτ hτ0 ha hγ n]
      exact hfa
    obtain ⟨G, hG⟩ := hfrange
    have hGb : G.val b = 0 := by
      have he := congrArg (fun F : automorphicSections τ n γ => F.val b) hG
      change (thetaProductSection hτ hτ0 ha).val b ^ 1 * G.val b = f.val b at he
      rw [pow_one, hfb] at he
      exact (mul_eq_zero.mp he).resolve_left hPb
    exact ⟨⟨G, hGb⟩, hG⟩

/-- Exact lower-degree dimension transfer for the two-point vanishing subspace. -/
theorem sectionTwoEval_kernel_finrank {τ a b γ : ℂ}
    (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hγ : γ ≠ 0) (hab : ¬ ∃ k : ℤ, b = a * τ ^ k) (n : ℤ) :
    Module.finrank ℂ (LinearMap.ker (sectionTwoEval τ n γ a b)) =
      Module.finrank ℂ (automorphicSections τ (n - 2) ((γ / (-a)) / (-b))) := by
  rw [← twoPointThetaMultiply_range_eq_twoEval_kernel hτ hτ0 ha hb hγ hab n,
    LinearMap.finrank_range_of_inj (twoPointThetaMultiply_injective hτ hτ0 ha n γ b)]
  rw [sectionEval_kernel_finrank hτ hτ0 hb
    (div_ne_zero hγ (pow_ne_zero 1 (neg_ne_zero.mpr ha))) (n - 1)]
  rw [pow_one, show n - (1 : ℤ) - 1 = n - 2 by ring]

end Nagata.W07

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_CubicMap
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Projective cubic maps, separation, local coordinates, and differentials
-/

section

/-!
# The actual projective map defined by three multiplier sections
-/

noncomputable section

namespace Nagata.W07

open Nagata.W08 Nagata.W21

/-- Independent values at two lifts force distinct actual projective images. -/
theorem cubicCoverMap_ne_of_kernel {τ γ : ℂ}
    (b : Module.Basis (Fin 3) ℂ (automorphicSections τ 3 γ))
    (hbase : ∀ z : ℂ, z ≠ 0 →
      Module.finrank ℂ (LinearMap.ker (sectionEval τ 3 γ z)) = 2)
    (z w : ℂˣ)
    (hker : Module.finrank ℂ (LinearMap.ker (sectionTwoEval τ 3 γ z w)) = 1) :
    cubicCoverMap b hbase z ≠ cubicCoverMap b hbase w := by
  intro he
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp he
  have hev : sectionEval τ 3 γ z = a • sectionEval τ 3 γ w := by
    apply b.ext
    intro i
    exact (congrFun ha i).symm
  obtain ⟨f, hfz, hfw⟩ := cubic_exists_section_separating τ γ z w
    (cubic_basis_finrank b) hker
  have heq := congrArg (fun L : automorphicSections τ 3 γ →ₗ[ℂ] ℂ => L f) hev
  change f.val z = a * f.val w at heq
  rw [hfz, hfw, mul_zero] at heq
  exact one_ne_zero heq

/-- The dimension-two divisor input proves injectivity of the genuine torus map. -/
theorem cubicTorusMap_injective (τ : ℂˣ) {γ : ℂ}
    (b : Module.Basis (Fin 3) ℂ (automorphicSections (τ : ℂ) 3 γ))
    (hbase : ∀ z : ℂ, z ≠ 0 →
      Module.finrank ℂ (LinearMap.ker (sectionEval τ 3 γ z)) = 2)
    (hsep : ∀ z w : ℂˣ, ¬ torusOrbitSetoid τ z w →
      Module.finrank ℂ (LinearMap.ker (sectionTwoEval τ 3 γ z w)) = 1) :
    Function.Injective (cubicTorusMap τ b hbase) := by
  intro p q
  refine Quotient.inductionOn₂ p q ?_
  intro z w hmap
  apply Quotient.sound
  by_contra hrel
  exact (cubicCoverMap_ne_of_kernel b hbase z w (hsep z w hrel)) hmap

end Nagata.W07

end
end

section

/-!
# Separation by genuine degree-three multiplier sections
-/

noncomputable section

namespace Nagata.W07

open Nagata.W08 Nagata.W21

theorem cubic_twoEval_kernel_dimension {τ γ z w : ℂ}
    (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (hγ : γ ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0)
    (hzw : ¬ ∃ k : ℤ, w = z * τ ^ k)
    (h1 : ∀ δ : ℂ, δ ≠ 0 → Module.finrank ℂ (automorphicSections τ 1 δ) = 1) :
    Module.finrank ℂ (LinearMap.ker (sectionTwoEval τ 3 γ z w)) = 1 := by
  rw [sectionTwoEval_kernel_finrank hτ hτ0 hz hw hγ hzw 3]
  exact h1 _ (div_ne_zero (div_ne_zero hγ (neg_ne_zero.mpr hz)) (neg_ne_zero.mpr hw))

end Nagata.W07

end
end

section

/-!
# Actual cubic map: no dimension or basis assumptions
-/
noncomputable section
namespace Nagata.W07
open Nagata.W08 Nagata.W21 Nagata.ProjectiveGeometry

theorem actualCubicMap_injective {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    {γ : ℂ} (hγ : γ ≠ 0) : Function.Injective (actualCubicMap hτ hτone hγ) := by
  apply cubicTorusMap_injective
  intro z w hrel
  apply cubic_twoEval_kernel_dimension (realPeriod_norm_lt_one hτ hτone)
    (cubicPeriod hτ).ne_zero hγ z.ne_zero w.ne_zero
  · rintro ⟨k, hk⟩
    apply hrel
    refine ⟨k, Units.ext ?_⟩
    simpa only [Units.val_mul, Units.val_zpow_eq_zpow_val, cubicPeriod_val, mul_comm]
      using hk.symm
  · intro δ hδ
    exact actualPositiveSection_finrank hτ hτone (by decide) hδ

end Nagata.W07

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_CubicRelations
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite-dimensional cubic relations among section products
-/

section

noncomputable section
namespace Nagata.W02

/-- More vectors than the dimension yield an actual nonzero finitely supported
coefficient vector annihilated by their linear-combination map. -/
theorem exists_nonzero_linearRelation {K V I : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] [Fintype I]
    (v : I → V) (hdim : Module.finrank K V < Fintype.card I) :
    ∃ c : I →₀ K, c ≠ 0 ∧ Finsupp.linearCombination K v c = 0 := by
  have hdep : ¬ LinearIndependent K v := by
    intro h
    exact (not_le_of_gt hdim) h.fintype_card_le_finrank
  obtain ⟨c, hc, hne⟩ := not_linearIndependent_iff_linearCombination.mp hdep
  exact ⟨c, hne, hc⟩

end Nagata.W02

end
end

section

noncomputable section
namespace Nagata.W02

theorem cubicExponent_sum (e : DegreeExponent 3) : ∑ i, e.val i = 3 := by
  simpa only [← Finsupp.degree_eq_sum] using e.property

theorem aeval_cubicMonomial_function {K X : Type*} [Field K]
    (s : Fin 3 → X → K) (e : DegreeExponent 3) :
    MvPolynomial.aeval s (MvPolynomial.monomial e.val (1 : K)) =
      fun z => ∏ i, s i z ^ e.val i := by
  rw [MvPolynomial.aeval_monomial, map_one, one_mul]
  rw [Finsupp.prod_pow]
  funext z
  simp

end Nagata.W02

end
end

section

/-! A genuine nonzero homogeneous cubic relation from the dimension of the
actual span of its ten evaluated monomials. The automorphic degree-nine
section-space dimension and product membership are explicit inputs. -/
noncomputable section
namespace Nagata.W02

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- The actual homogeneous degree-three exponent space has ten monomials. -/
theorem card_cubicExponent : Fintype.card (DegreeExponent 3) = 10 := by
  rw [card_degreeExponent]
  decide

/-- Ten actual cubic monomials in a subspace of dimension at most nine give a
nonzero genuine homogeneous cubic vanishing on the three algebra elements.
This theorem does not assert smoothness, irreducibility, or image equality. -/
theorem exists_nonzero_homogeneousCubic_relation (s : Fin 3 → A)
    (W : Submodule K A) [Module.Finite K W]
    (hdim : Module.finrank K W ≤ 9)
    (hmon : ∀ e : DegreeExponent 3,
      MvPolynomial.aeval s (MvPolynomial.monomial e.val (1 : K)) ∈ W) :
    ∃ P : MvPolynomial (Fin 3) K,
      P ≠ 0 ∧ P.IsHomogeneous 3 ∧ MvPolynomial.aeval s P = 0 := by
  let v : DegreeExponent 3 → W := fun e => ⟨_, hmon e⟩
  have hd : Module.finrank K W < Fintype.card (DegreeExponent 3) := by
    rw [card_cubicExponent]
    omega
  obtain ⟨c, hcne, hc⟩ := exists_nonzero_linearRelation v hd
  let F := (homogeneousCoefficientEquiv K 3).symm c
  have hFne : F ≠ 0 := by
    intro hz
    apply hcne
    have h := congrArg (homogeneousCoefficientEquiv K 3) hz
    simpa only [F, LinearEquiv.apply_symm_apply, map_zero] using h
  refine ⟨F.val, ?_, F.property, ?_⟩
  · intro hz
    exact hFne (Subtype.ext hz)
  · change MvPolynomial.aeval s
      (((homogeneousCoefficientEquiv K 3).symm c) : MvPolynomial (Fin 3) K) = 0
    rw [aeval_homogeneousCoefficientEquiv_symm]
    have hambient := congrArg (fun x : W => (x : A)) hc
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum,
      Submodule.coe_smul, Submodule.coe_zero, v] using hambient

end Nagata.W02

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_CubicGeometry
attribute [-simp] _root_.OAI.Nagata.W06.TorusConfiguration.actualMarkedVector_left _root_.OAI.Nagata.W06.TorusConfiguration.actualMarkedVector_right _root_.OAI.Nagata.W06.TorusConfiguration.sourceCoordinateSections_val _root_.OAI.Nagata.Workers.W10.highCoefficientMap_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Cubic relations, closed embeddings, image containment, and gradients
-/

section

/-! Actual cubic monomials in degree-three sections belong to degree nine. -/
namespace Nagata.W21
open scoped BigOperators
open Nagata.W08

theorem cubicSectionProduct_mem {τ γ : ℂ}
    (b : Fin 3 → automorphicSections τ 3 γ) (e : Fin 3 → ℕ)
    (he : ∑ i, e i = 3) :
    (fun z ↦ ∏ i, (b i).val z ^ e i) ∈ automorphicSections τ 9 (γ ^ 3) := by
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [(b _).property.1]
    rw [Finset.prod_pow_eq_pow_sum, he]
    exact zero_pow (by decide)
  · intro z hz
    exact DifferentiableAt.fun_finsetProd fun i _ ↦ ((b i).property.2.1 z hz).pow (e i)
  · intro z hz
    change (∏ i, (b i).val (τ * z) ^ e i) =
      γ ^ 3 * z ^ (-9 : ℤ) * ∏ i, (b i).val z ^ e i
    simp_rw [(b _).property.2.2 z hz, mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, he]
    have hp : (z ^ (-3 : ℤ)) ^ (3 : ℕ) = z ^ (-9 : ℤ) := by
      rw [← zpow_natCast, ← zpow_mul]
      rfl
    rw [hp]

end Nagata.W21

end

section

/-! A genuine cubic equation for the actual section evaluation map.
The degree-nine section dimension remains an explicitly listed input. -/
namespace Nagata.W21
open Nagata.W08

/-- The actual evaluation coordinates satisfy a nonzero homogeneous cubic,
conditional only here on the separately proved degree-nine section dimension. -/
theorem exists_cubicRelation_of_degreeNine_dimension {τ γ : ℂ}
    (b : Fin 3 → automorphicSections τ 3 γ)
    [Module.Finite ℂ (automorphicSections τ 9 (γ ^ 3))]
    (hdim : Module.finrank ℂ (automorphicSections τ 9 (γ ^ 3)) ≤ 9) :
    ∃ P : MvPolynomial (Fin 3) ℂ,
      P ≠ 0 ∧ P.IsHomogeneous 3 ∧
      MvPolynomial.aeval (fun i ↦ (b i).val) P = 0 := by
  apply Nagata.W02.exists_nonzero_homogeneousCubic_relation
    (fun i ↦ (b i).val) (automorphicSections τ 9 (γ ^ 3)) hdim
  intro e
  rw [Nagata.W02.aeval_cubicMonomial_function]
  exact cubicSectionProduct_mem b e.val (Nagata.W02.cubicExponent_sum e)

/-- The cubic equation vanishes at every actual evaluation vector, including
all lifts used by the projective quotient map. -/
theorem exists_cubicEquation_of_degreeNine_dimension {τ γ : ℂ}
    (b : Fin 3 → automorphicSections τ 3 γ)
    [Module.Finite ℂ (automorphicSections τ 9 (γ ^ 3))]
    (hdim : Module.finrank ℂ (automorphicSections τ 9 (γ ^ 3)) ≤ 9) :
    ∃ P : MvPolynomial (Fin 3) ℂ,
      P ≠ 0 ∧ P.IsHomogeneous 3 ∧ ∀ z : ℂ,
      MvPolynomial.aeval (fun i ↦ (b i).val z) P = 0 := by
  obtain ⟨P, hP, hhom, he⟩ := exists_cubicRelation_of_degreeNine_dimension b hdim
  refine ⟨P, hP, hhom, ?_⟩
  intro z
  have h := congrArg (Pi.evalAlgHom ℂ (fun _ : ℂ ↦ ℂ) z) he
  simpa only [MvPolynomial.comp_aeval_apply, map_zero, Pi.evalAlgHom_apply] using h

end Nagata.W21

end

section

namespace Nagata.W21
open Nagata.W07 Nagata.W08 Nagata.W16

/-- A homogeneous equation vanishing on the evaluation coordinates vanishes
on the canonical representative of every image point. -/
theorem cubicTorusMap_on_curve (τ : ℂˣ) {γ : ℂ}
    (b : Module.Basis (Fin 3) ℂ (automorphicSections (τ : ℂ) 3 γ))
    (hbase : ∀ z : ℂ, z ≠ 0 →
      Module.finrank ℂ (LinearMap.ker (sectionEval τ 3 γ z)) = 2)
    {d : ℕ} (G : NonzeroHomogeneousForm d)
    (hG : ∀ z : ℂ, z ≠ 0 → MvPolynomial.eval (cubicEvaluationVector b z) G.polynomial = 0)
    (q : TorusPoint τ) : MvPolynomial.eval (cubicTorusMap τ b hbase q).rep G.polynomial = 0 := by
  refine Quotient.inductionOn q ?_
  intro z
  change MvPolynomial.eval (Projectivization.mk ℂ (cubicEvaluationVector b z)
    (cubicEvaluationVector_ne_zero b (hbase z z.ne_zero))).rep G.polynomial = 0
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep ℂ (cubicEvaluationVector b z)
    (cubicEvaluationVector_ne_zero b (hbase z z.ne_zero))
  rw [← hu]
  change MvPolynomial.eval (fun i ↦ (u : ℂ) * cubicEvaluationVector b z i) G.polynomial = 0
  rw [homogeneous_eval_scale G.homogeneous, hG z z.ne_zero, mul_zero]

end Nagata.W21

end

section

/-! Actual linear equations obtained from degree-three sections in a chosen basis. -/
noncomputable section
namespace Nagata.W21
open Nagata.W07 Nagata.W08 Nagata.W16
open scoped BigOperators

theorem sectionLinePolynomial_homogeneous {τ γ : ℂ}
    (b : Module.Basis (Fin 3) ℂ (automorphicSections τ 3 γ))
    (f : automorphicSections τ 3 γ) : (sectionLinePolynomial b f).IsHomogeneous 1 := by
  apply MvPolynomial.IsHomogeneous.sum
  intro i _
  exact MvPolynomial.isHomogeneous_C_mul_X _ _

/-- Evaluating the actual linear equation recovers the section itself. -/
theorem sectionLinePolynomial_eval {τ γ : ℂ}
    (b : Module.Basis (Fin 3) ℂ (automorphicSections τ 3 γ))
    (f : automorphicSections τ 3 γ) (z : ℂ) :
    MvPolynomial.eval (cubicEvaluationVector b z) (sectionLinePolynomial b f) = f.val z := by
  have he := congrArg (fun s : automorphicSections τ 3 γ ↦ s.val z) (b.sum_repr f)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at he
  simpa only [sectionLinePolynomial, map_sum, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, cubicEvaluationVector] using he

/-- A nonzero actual section gives a nonzero projective line equation. -/
theorem sectionLinePolynomial_ne_zero {τ γ : ℂ}
    (b : Module.Basis (Fin 3) ℂ (automorphicSections τ 3 γ))
    {f : automorphicSections τ 3 γ} (hf : f ≠ 0) : sectionLinePolynomial b f ≠ 0 := by
  intro hL
  apply hf
  apply Subtype.ext
  funext z
  have he := sectionLinePolynomial_eval b f z
  rw [hL, map_zero] at he
  exact he.symm

/-- A zero of the section maps to a point on the literal projective line. -/
theorem sectionLinePolynomial_vanishes_at_image (τ : ℂˣ) {γ : ℂ}
    (b : Module.Basis (Fin 3) ℂ (automorphicSections (τ : ℂ) 3 γ))
    (hbase : ∀ z : ℂ, z ≠ 0 →
      Module.finrank ℂ (LinearMap.ker (sectionEval τ 3 γ z)) = 2)
    (f : automorphicSections (τ : ℂ) 3 γ) (z : ℂˣ) (hz : f.val z = 0) :
    MvPolynomial.eval (cubicCoverMap b hbase z).rep (sectionLinePolynomial b f) = 0 := by
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep ℂ (cubicEvaluationVector b z)
    (cubicEvaluationVector_ne_zero b (hbase z z.ne_zero))
  change MvPolynomial.eval (Projectivization.mk ℂ (cubicEvaluationVector b z)
    (cubicEvaluationVector_ne_zero b (hbase z z.ne_zero))).rep _ = 0
  rw [← hu]
  change MvPolynomial.eval (fun i ↦ (u : ℂ) * cubicEvaluationVector b z i) _ = 0
  rw [homogeneous_eval_scale (sectionLinePolynomial_homogeneous b f),
    sectionLinePolynomial_eval, hz, mul_zero]

end Nagata.W21

end
end

section

/-! Source 02, cubic embedding and local normal frames: the cubic Jacobian
condition is independent of the actual homogeneous representative. -/
namespace Nagata.W21
open Nagata.W07 Nagata.W08 Nagata.W16

 theorem cubic_gradient_scale_iff (G : MvPolynomial (Fin 3) ℂ)
    (hG : G.IsHomogeneous 3) (x : Fin 3 → ℂ) (u : ℂ) (hu : u ≠ 0) :
    (∃ i, MvPolynomial.eval (u • x) (MvPolynomial.pderiv i G) ≠ 0) ↔
      ∃ i, MvPolynomial.eval x (MvPolynomial.pderiv i G) ≠ 0 := by
  have he (i : Fin 3) :
      MvPolynomial.eval (u • x) (MvPolynomial.pderiv i G) =
        u ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv i G) := by
    exact homogeneous_eval_scale (show (MvPolynomial.pderiv i G).IsHomogeneous 2 from hG.pderiv) x u
  simp only [he, ne_eq, mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0), hu,
    false_or]

 theorem cubic_gradient_mk_rep_iff (G : MvPolynomial (Fin 3) ℂ)
    (hG : G.IsHomogeneous 3) (x : Fin 3 → ℂ) (hx : x ≠ 0) :
    (∃ i, MvPolynomial.eval (Projectivization.mk ℂ x hx).rep
      (MvPolynomial.pderiv i G) ≠ 0) ↔
      ∃ i, MvPolynomial.eval x (MvPolynomial.pderiv i G) ≠ 0 := by
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep ℂ x hx
  rw [← hu]
  exact cubic_gradient_scale_iff G hG x (u : ℂ) u.ne_zero

 theorem actualCubicMap_gradient_iff {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    {γ : ℂ} (hγ : γ ≠ 0) (G : MvPolynomial (Fin 3) ℂ)
    (hG : G.IsHomogeneous 3) (z : ℂˣ) :
    (∃ i, MvPolynomial.eval
      (actualCubicMap hτ hτone hγ (torusPointMk (cubicPeriod hτ) z)).rep
      (MvPolynomial.pderiv i G) ≠ 0) ↔
      ∃ i, MvPolynomial.eval (cubicEvaluationVector (actualCubicBasis hτ hτone hγ) z)
        (MvPolynomial.pderiv i G) ≠ 0 :=
  cubic_gradient_mk_rep_iff G hG _ _

end Nagata.W21

end

section

/-! Actual lines meeting the embedded torus in three distinct marked points. -/
noncomputable section
namespace Nagata.W21
open Nagata.W07 Nagata.W08 Nagata.ProjectiveGeometry

/-- Through every image point there is an actual line with three distinct image
points. The line does not vanish identically on the torus. -/
theorem exists_threePointLine_through_image {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    {γ : ℂ} (hγ : γ ≠ 0) (q : TorusPoint (cubicPeriod hτ)) :
    ∃ (L : MvPolynomial (Fin 3) ℂ) (p : Fin 3 → PlanePoint),
      L ≠ 0 ∧ L.IsHomogeneous 1 ∧ Function.Injective p ∧
      p 0 = actualCubicMap hτ hτone hγ q ∧
      (∀ i, p i ∈ Set.range (actualCubicMap hτ hτone hγ)) ∧
      (∀ i, MvPolynomial.eval (p i).rep L = 0) ∧
      ∃ z : ℂ, z ≠ 0 ∧
        MvPolynomial.eval (cubicEvaluationVector (actualCubicBasis hτ hτone hγ) z) L ≠ 0 := by
  refine Quotient.inductionOn q ?_
  intro a
  obtain ⟨m, s, hm0, hm, hd, _, hs, _, hz, _⟩ :=
    exists_cubic_three_simple_zeros_pos_real hτ hτone hγ a.ne_zero
  let b := actualCubicBasis hτ hτone hγ
  let u : Fin 3 → ℂˣ := fun i ↦ Units.mk0 (m i) (hm i)
  let p : Fin 3 → PlanePoint := fun i ↦ actualCubicMap hτ hτone hγ
    (torusPointMk (cubicPeriod hτ) (u i))
  refine ⟨sectionLinePolynomial b s, p, sectionLinePolynomial_ne_zero b hs,
    sectionLinePolynomial_homogeneous b s, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    by_contra hne
    have he := actualCubicMap_injective hτ hτone hγ hij
    obtain ⟨k, hk⟩ := (torusPointMk_eq_iff (cubicPeriod hτ) (u j) (u i)).mp he.symm
    have hc := congrArg (fun v : ℂˣ ↦ (v : ℂ)) hk
    apply hd hne k
    simpa only [Units.val_mul, Units.val_zpow_eq_zpow_val, cubicPeriod_val,
      u, Units.val_mk0, mul_comm] using hc.symm
  · change actualCubicMap hτ hτone hγ (torusPointMk (cubicPeriod hτ) (u 0)) =
      actualCubicMap hτ hτone hγ (torusPointMk (cubicPeriod hτ) a)
    congr 2
    apply Units.ext
    exact hm0
  · intro i
    exact ⟨torusPointMk (cubicPeriod hτ) (u i), rfl⟩
  · intro i
    apply sectionLinePolynomial_vanishes_at_image (cubicPeriod hτ) b
      (fun _ hw ↦ actualCubic_eval_kernel_dimension hτ hτone hγ hw) s (u i)
    exact (hz (m i) (hm i)).mpr ⟨i, 0, by simp⟩
  · by_contra h
    apply hs
    apply automorphicSections_ext
    intro z hzne
    change s.val z = 0
    rw [← sectionLinePolynomial_eval b s z]
    exact not_ne_iff.mp (fun hne ↦ h ⟨z, hzne, hne⟩)

end Nagata.W21

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_RelationIdeals
attribute [-simp] _root_.OAI.Nagata.W06.TorusConfiguration.sourceCoordinateSections_val _root_.OAI.Nagata.Workers.W10.highCoefficientMap_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Polynomial relation ideals, generators, and prime relations
-/

section

/-! The actual ideal of polynomial relations among three complex cover functions.
Membership means vanishing at every nonzero complex argument. No image geometry,
homogeneity, holomorphicity, or primeness is built into the definition. -/
noncomputable section
namespace Nagata.Workers.W25

/-- The constant one never vanishes, since the punctured plane contains one. -/
theorem one_not_mem_polynomialRelationIdeal (s : Fin 3 → ℂ → ℂ) :
    (1 : MvPolynomial (Fin 3) ℂ) ∉ polynomialRelationIdeal s := by
  intro h
  have hz := (mem_polynomialRelationIdeal s 1).mp h 1 one_ne_zero
  simp at hz

/-- Properness is unconditional and does not assume an algebraic image theorem. -/
theorem polynomialRelationIdeal_ne_top (s : Fin 3 → ℂ → ℂ) :
    polynomialRelationIdeal s ≠ ⊤ := by
  intro h
  exact one_not_mem_polynomialRelationIdeal s (h ▸ trivial)

end Nagata.Workers.W25

end
end

section

namespace Nagata.Workers.W25

theorem relation_generator_dvd_iff (s : Fin 3 → ℂ → ℂ)
    (G : MvPolynomial (Fin 3) ℂ)
    (hI : polynomialRelationIdeal s = Ideal.span ({G} : Set (MvPolynomial (Fin 3) ℂ)))
    (P : MvPolynomial (Fin 3) ℂ) :
    G ∣ P ↔ ∀ z : ℂ, z ≠ 0 → MvPolynomial.eval (fun i => s i z) P = 0 := by
  rw [← mem_polynomialRelationIdeal s P, hI, Ideal.mem_span_singleton]

theorem exists_eval_ne_zero_of_not_dvd_relation_generator (s : Fin 3 → ℂ → ℂ)
    (G : MvPolynomial (Fin 3) ℂ)
    (hI : polynomialRelationIdeal s = Ideal.span ({G} : Set (MvPolynomial (Fin 3) ℂ)))
    (P : MvPolynomial (Fin 3) ℂ) (hP : ¬ G ∣ P) :
    ∃ z : ℂ, z ≠ 0 ∧ MvPolynomial.eval (fun i => s i z) P ≠ 0 := by
  classical
  by_contra h
  apply hP
  apply (relation_generator_dvd_iff s G hI P).mpr
  intro z hz
  by_contra he
  exact h ⟨z, hz, he⟩

end Nagata.Workers.W25

end

section

/-! Genuine analytic primeness and cubic containment for the actual cover map. -/
namespace Nagata.Workers.W25

/-- The identity principle on the connected punctured plane makes its polynomial
relation ideal prime. Holomorphicity is an explicit, ordinary function hypothesis. -/
theorem polynomialRelationIdeal_isPrime (s : Fin 3 → ℂ → ℂ)
    (hs : ∀ i, DifferentiableOn ℂ (s i) {z : ℂ | z ≠ 0}) :
    (polynomialRelationIdeal s).IsPrime := by
  refine Ideal.isPrime_iff.mpr ⟨polynomialRelationIdeal_ne_top s, ?_⟩
  intro P Q hPQ
  simpa only [mem_polynomialRelationIdeal] using
    Nagata.W19.polynomial_eval_punctured_mul_zero s hs P Q
      ((mem_polynomialRelationIdeal s (P * Q)).mp hPQ)

/-- Specialization to actual degree-three automorphic sections, with their
holomorphicity derived from membership in the concrete section space. -/
theorem cubicSectionRelationIdeal_isPrime {τ γ : ℂ}
    (b : Fin 3 → Nagata.W08.automorphicSections τ 3 γ) :
    (polynomialRelationIdeal (fun i => (b i).val)).IsPrime :=
  polynomialRelationIdeal_isPrime _
    (fun i z hz => ((b i).property.2.1 z hz).differentiableWithinAt)

/-- The actual cubic relation belongs to the relation ideal. Only the stated
finite-dimensional degree-nine section input is used here. -/
theorem exists_cubic_mem_relationIdeal {τ γ : ℂ}
    (b : Fin 3 → Nagata.W08.automorphicSections τ 3 γ)
    [Module.Finite ℂ (Nagata.W08.automorphicSections τ 9 (γ ^ 3))]
    (hdim : Module.finrank ℂ (Nagata.W08.automorphicSections τ 9 (γ ^ 3)) ≤ 9) :
    ∃ P : MvPolynomial (Fin 3) ℂ, P ≠ 0 ∧ P.IsHomogeneous 3 ∧
      P ∈ polynomialRelationIdeal (fun i => (b i).val) := by
  obtain ⟨P, hP, hhom, heval⟩ :=
    Nagata.W21.exists_cubicEquation_of_degreeNine_dimension b hdim
  refine ⟨P, hP, hhom, (mem_polynomialRelationIdeal _ P).mpr ?_⟩
  intro z _
  exact heval z

end Nagata.Workers.W25

end

section

/-! Actual distinct basis sections satisfy no nontrivial linear equation on C*.
The zero extension at the omitted point allows ordinary basis linear independence
to apply to the pointwise relation. -/
namespace Nagata.Workers.W25

theorem basis_pair_linear_relation_trivial {τ γ : ℂ}
    (b : Module.Basis (Fin 3) ℂ (Nagata.W08.automorphicSections τ 3 γ))
    (i j : Fin 3) (hij : i ≠ j) (a c : ℂ)
    (hrel : MvPolynomial.C a * MvPolynomial.X i + MvPolynomial.C c * MvPolynomial.X j ∈
      polynomialRelationIdeal (fun k => (b k).val)) : a = 0 ∧ c = 0 := by
  have hsec : a • b i + c • b j = 0 := by
    apply Subtype.ext
    funext z
    by_cases hz : z = 0
    · subst z
      change a * (b i).val 0 + c * (b j).val 0 = 0
      rw [(b i).property.1, (b j).property.1, mul_zero, mul_zero, add_zero]
    · have heval := (mem_polynomialRelationIdeal _ _).mp hrel z hz
      change a * (b i).val z + c * (b j).val z = 0
      simpa only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] using heval
  constructor
  · have h := congrArg (fun f => b.repr f i) hsec
    simpa [hij, Ne.symm hij] using h
  · have h := congrArg (fun f => b.repr f j) hsec
    simpa [hij, Ne.symm hij] using h

end Nagata.Workers.W25

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_NormalPolynomials
attribute [-simp] _root_.OAI.Nagata.W06.TorusConfiguration.sourceCoordinateSections_val _root_.OAI.Nagata.Workers.W10.highCoefficientMap_apply _root_.OAI.Nagata.Workers.W17.affineCoordinateMotion_eval
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Normal frame identities, restricted polynomials, and automorphy
-/

section

/-! Genuine homogeneous coefficient evaluation on actual automorphic coordinate
sections. This is a restriction bridge, not an assertion that the coordinates
embed a plane cubic or that nonzero residue classes remain nonzero. -/
noncomputable section
namespace Nagata.Workers.W17

/-- Evaluating an actual multivariate polynomial in holomorphic coordinate
functions gives a holomorphic function on their common genuine domain. -/
theorem differentiableAt_mvPolynomial_section_eval
    {σ : Type*} {τ L : ℂ} {N : ℤ}
    (X : σ → Nagata.W08.automorphicSections τ N L)
    (T : MvPolynomial σ ℂ) (z : ℂ) (hz : z ≠ 0) :
    DifferentiableAt ℂ (fun w => MvPolynomial.eval (fun i => (X i).val w) T) z := by
  induction T using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ =>
      simp only [map_add]
      exact hP.add hQ
  | mul_X P i hP =>
      simp only [map_mul, MvPolynomial.eval_X]
      exact hP.mul ((X i).property.2.1 z hz)

/-- Homogeneous evaluation has the exact multiplied degree and multiplier. -/
theorem homogeneous_section_eval_automorphy
    {σ : Type*} {τ L : ℂ} {N : ℤ}
    (X : σ → Nagata.W08.automorphicSections τ N L)
    (T : MvPolynomial σ ℂ) (n : ℕ) (hT : T.IsHomogeneous n)
    (z : ℂ) (hz : z ≠ 0) :
    MvPolynomial.eval (fun i => (X i).val (τ*z)) T =
      L^n * z^(-(N*(n:ℤ))) * MvPolynomial.eval (fun i => (X i).val z) T := by
  have hcoord : (fun i => (X i).val (τ*z)) =
      fun i => (L*z^(-N)) * (X i).val z := by
    funext i
    exact (X i).property.2.2 z hz
  rw [hcoord, Nagata.W16.homogeneous_eval_scale hT, mul_pow]
  have hp : (z^(-N))^n = z^(-(N*(n:ℤ))) := by
    rw [← zpow_natCast, ← zpow_mul]
    congr 1
    ring
  rw [hp]

/-- The forced-zero extension is an actual section with the precise degree.
The punctured-domain convention is preserved even for constant polynomials. -/
theorem homogeneous_eval_mem_automorphicSections
    {σ : Type*} {τ L : ℂ} {N : ℤ} (hτ : τ ≠ 0)
    (X : σ → Nagata.W08.automorphicSections τ N L)
    (T : MvPolynomial σ ℂ) (n : ℕ) (hT : T.IsHomogeneous n) :
    Nagata.W08.normalizeAtZero (fun z => MvPolynomial.eval (fun i => (X i).val z) T) ∈
      Nagata.W08.automorphicSections τ (N*(n:ℤ)) (L^n) := by
  apply Nagata.W08.normalizeAtZero_mem_automorphicSections hτ
  · intro z hz
    exact differentiableAt_mvPolynomial_section_eval X T z hz
  · intro z hz
    exact homogeneous_section_eval_automorphy X T n hT z hz

end Nagata.Workers.W17

end
end

section

/-! Coefficientwise restriction of an actual ambient normal polynomial.
Zero-extension at the removed origin is additive, not unital; `mapRange`
therefore retains the correct punctured-plane representation for constants. -/
noncomputable section
namespace Nagata.Workers.W17

variable {σ : Type*}

/-- The finite degree bound survives restriction, including at the forced-zero origin. -/
theorem restrictedNormalPolynomial_bound
    (X : σ → ℂ → ℂ) (F : Polynomial (MvPolynomial σ ℂ)) (N : ℕ)
    (hF : ∀ j, N < j → F.coeff j = 0) :
    ∀ j, N < j → (restrictedNormalPolynomial X F).coeff j = 0 := by
  intro j hj
  simp only [restrictedNormalPolynomial_coeff, hF j hj, restrictedCoefficient_zero]

/-- Coefficient restriction commutes with every genuine point evaluation. -/
theorem restrictedNormalPolynomial_map_evaluation
    (X : σ → ℂ → ℂ) (F : Polynomial (MvPolynomial σ ℂ)) (z : ℂ) (hz : z ≠ 0) :
    (restrictedNormalPolynomial X F).map (functionEvaluation z) =
      F.map (MvPolynomial.eval (fun i => X i z)) := by
  ext j
  simp only [Polynomial.coeff_map, restrictedNormalPolynomial_coeff]
  change Nagata.W08.normalizeAtZero (fun z => MvPolynomial.eval (fun i => X i z) (F.coeff j)) z = _
  exact Nagata.W08.normalizeAtZero_of_ne _ hz

/-- Exact scalar expression in the covering frame, needed for the local normal jets. -/
theorem restrictedNormalPolynomial_scalarExpression
    (X : σ → ℂ → ℂ) (F : Polynomial (MvPolynomial σ ℂ))
    (z w : ℂ) (hz : z ≠ 0) :
    Nagata.CoefficientSpaces.scalarExpression (restrictedNormalPolynomial X F) z w =
      (F.map (MvPolynomial.eval (fun i => X i z))).eval w := by
  have he : Nagata.CoefficientSpaces.scalarExpression (restrictedNormalPolynomial X F) z w =
      Polynomial.eval₂ (functionEvaluation z) w (restrictedNormalPolynomial X F) := by
    rw [Polynomial.eval₂_eq_sum]
    rfl
  rw [he, Polynomial.eval₂_eq_eval_map, restrictedNormalPolynomial_map_evaluation X F z hz]

theorem restrictedNormalPolynomial_source_sections
    {τ L : ℂ} (hτ : τ ≠ 0)
    (X : σ → Nagata.W08.automorphicSections τ 3 L)
    (F : Polynomial (MvPolynomial σ ℂ)) (d : ℕ)
    (hhom : ∀ j, (F.coeff j).IsHomogeneous (d-3*j))
    (hbound : ∀ j, d/3 < j → F.coeff j = 0) :
    ∀ j : ℕ, (restrictedNormalPolynomial (fun i => (X i).val) F).coeff j ∈
      Nagata.W08.automorphicSections τ (3*((d:ℤ)-3*(j:ℤ))) (L^((d:ℤ)-3*(j:ℤ))) := by
  intro j
  by_cases hj : j ≤ d/3
  · have hle : 3*j ≤ d := by omega
    have he : ((d-3*j:ℕ):ℤ) = (d:ℤ)-3*(j:ℤ) := by omega
    rw [restrictedNormalPolynomial_coeff, ← he, zpow_natCast]
    exact homogeneous_eval_mem_automorphicSections hτ X (F.coeff j) (d-3*j) (hhom j)
  · rw [restrictedNormalPolynomial_coeff, hbound j (Nat.lt_of_not_ge hj), restrictedCoefficient_zero]
    exact Submodule.zero_mem _

end Nagata.Workers.W17

end
end

section

/-! Exact homogeneous-frame transformation for the actual normal polynomial.
This identity is algebraic and holds in every projective affine chart. -/
noncomputable section
namespace Nagata.Workers.W17
open scoped BigOperators

/-- Evaluation commutes with the actual two-variable projective chart map. -/
theorem eval_directChartHom (c : Fin 3) (T : MvPolynomial (Fin 3) ℂ)
    (v : Fin 2 → ℂ) :
    MvPolynomial.eval v (Nagata.W27.directChartHom c T) =
      MvPolynomial.eval (Fin.insertNth (α := fun _ : Fin 3 => ℂ) c 1 v) T := by
  have he : (MvPolynomial.eval v).comp (Nagata.W27.directChartHom c) =
      MvPolynomial.eval (Fin.insertNth (α := fun _ : Fin 3 => ℂ) c 1 v) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [Nagata.W27.directChartHom]
    · intro a
      by_cases ha : a = c
      · subst a
        simp [Nagata.W27.directChartHom]
      · obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq ha
        simp [Nagata.W27.directChartHom]
  exact RingHom.congr_fun he T

/-- Normalizing a nonzero chart coordinate reconstructs the genuine cone vector. -/
theorem scaled_chart_vector (c : Fin 3) (x : Fin 3 → ℂ) (hx : x c ≠ 0) :
    (x c) • Fin.insertNth (α := fun _ : Fin 3 => ℂ) c 1 (fun b => x (c.succAbove b) / x c) = x := by
  funext a
  by_cases ha : a = c
  · subst a
    simp
  · obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq ha
    simp [smul_eq_mul, mul_div_cancel₀ _ hx]

/-- The homogeneous normal polynomial transforms by weight d, and its fiber
coordinate by weight k. This supplies the exact covering-frame scalar identity. -/
theorem normal_polynomial_frame_identity
    (I : Finset ℕ) (j : ℕ → ℕ) (T : ℕ → MvPolynomial (Fin 3) ℂ)
    (d k : ℕ) (hhom : ∀ α ∈ I, (T α).IsHomogeneous (d-k*j α))
    (hbound : ∀ α ∈ I, k*j α ≤ d)
    (c : Fin 3) (x : Fin 3 → ℂ) (hx : x c ≠ 0) (w : ℂ) :
    (∑ α ∈ I, w^j α * MvPolynomial.eval x (T α)) =
      (x c)^d * ∑ α ∈ I, (w/(x c)^k)^j α *
        MvPolynomial.eval (fun b => x (c.succAbove b)/x c)
          (Nagata.W27.directChartHom c (T α)) := by
  have he := Nagata.W16.AssociatedBundle.weightedEval_scale I T j d k hhom hbound
    (Fin.insertNth (α := fun _ : Fin 3 => ℂ) c 1 (fun b => x (c.succAbove b)/x c)) (w/(x c)^k) (x c)
  rw [scaled_chart_vector c x hx, mul_div_cancel₀ w (pow_ne_zero k hx)] at he
  simpa only [Nagata.W16.AssociatedBundle.weightedEval, eval_directChartHom,
    mul_comm] using he

end Nagata.Workers.W17

end
end

section

namespace Nagata.Workers.W17

/-- The actual restriction of a polynomial with nonzero residue remains nonzero
once the actual ideal of coordinate relations is identified with the equation. -/
theorem restrictedNormalPolynomial_ne_zero_of_principal_relations
    (X : Fin 3 → ℂ → ℂ) (G : MvPolynomial (Fin 3) ℂ)
    (hrelations : Nagata.Workers.W25.polynomialRelationIdeal X = Ideal.span ({G} : Set _))
    (F : Polynomial (MvPolynomial (Fin 3) ℂ))
    (hF : F.map (Ideal.Quotient.mk (Ideal.span ({G} : Set (MvPolynomial (Fin 3) ℂ)))) ≠ 0) :
    restrictedNormalPolynomial X F ≠ 0 := by
  intro hz
  apply hF
  ext j
  rw [Polynomial.coeff_map, Polynomial.coeff_zero]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [← hrelations, Nagata.Workers.W25.mem_polynomialRelationIdeal]
  intro z hz0
  have hc := congrArg (fun P : Polynomial (ℂ → ℂ) => P.coeff j z) hz
  simpa only [restrictedNormalPolynomial_coeff, restrictedCoefficient,
    Nagata.W08.normalizeAtZero_of_ne _ hz0, Polynomial.coeff_zero, Pi.zero_apply] using hc

end Nagata.Workers.W17

end

section

/-! Actual affine-coordinate swap for the alternative smooth normal direction.
This is the algebraic transport needed when the nonzero normal partial is X0
rather than X1 in the fixed ordered projective chart. -/
noncomputable section
namespace Nagata.Workers.W17
open Nagata.Workers.W28

theorem eval_affineSwap (P : MvPolynomial (Fin 2) ℂ) (p : ComplexPlane) :
    planePolynomialEval (affineSwap P) p = planePolynomialEval P p.swap := by
  change MvPolynomial.eval (fun i : Fin 2 => if i = 0 then p.1 else p.2)
    (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) P) = _
  rw [MvPolynomial.eval_rename]
  apply congrArg (fun v : Fin 2 → ℂ => MvPolynomial.eval v P)
  funext i
  fin_cases i <;> simp

/-- Every actual ordinary multiplicity condition survives the coordinate swap. -/
theorem order_affineSwap_iff (P : MvPolynomial (Fin 2) ℂ) (p : ComplexPlane) (m : ℕ) :
    Nagata.AffineMultiplicity.orderAtLeast
      (fun i : Fin 2 => if i = 0 then p.2 else p.1) m (affineSwap P) ↔
    Nagata.AffineMultiplicity.orderAtLeast
      (fun i : Fin 2 => if i = 0 then p.1 else p.2) m P := by
  apply Nagata.AffineMultiplicity.orderAtLeast_equiv_iff _ _ affineSwap
  intro Q
  exact eval_affineSwap Q p.swap

/-- Swapping the actual variables commutes with the finite G-adic family. -/
theorem affineSwap_factoredPlaneFamily
    (I : Finset ℕ) (j : ℕ → ℕ) (R : ℕ → MvPolynomial (Fin 2) ℂ)
    (G : MvPolynomial (Fin 2) ℂ) (s : ℂ) :
    affineSwap (factoredPlaneFamily I j R G s) =
      factoredPlaneFamily I j (fun α => affineSwap (R α)) (affineSwap G) s := by
  simp [factoredPlaneFamily, affineSwap, map_sum, map_mul, map_pow]

/-- The alternative normal partial becomes the standard one after swapping. -/
theorem partialY_affineSwap (G : MvPolynomial (Fin 2) ℂ) (p : ComplexPlane) :
    planePolynomialEval (MvPolynomial.pderiv 1 (affineSwap G)) p.swap =
      planePolynomialEval (MvPolynomial.pderiv 0 G) p := by
  have hd := MvPolynomial.pderiv_rename (Equiv.swap (0 : Fin 2) 1).injective (0 : Fin 2) G
  have hd' : MvPolynomial.pderiv 1 (affineSwap G) = affineSwap (MvPolynomial.pderiv 0 G) := by
    simpa [affineSwap] using hd
  rw [hd', eval_affineSwap]
  rfl

/-- The other derivative coordinate is exchanged at the same actual point. -/
theorem partialX_affineSwap (G : MvPolynomial (Fin 2) ℂ) (p : ComplexPlane) :
    planePolynomialEval (MvPolynomial.pderiv 0 (affineSwap G)) p.swap =
      planePolynomialEval (MvPolynomial.pderiv 1 G) p := by
  have hd := MvPolynomial.pderiv_rename (Equiv.swap (0 : Fin 2) 1).injective (1 : Fin 2) G
  have hd' : MvPolynomial.pderiv 0 (affineSwap G) = affineSwap (MvPolynomial.pderiv 1 G) := by
    simpa [affineSwap] using hd
  rw [hd', eval_affineSwap]
  rfl

/-- The actual normal displacement is unchanged when both variables and
velocity coordinates are swapped. -/
theorem polynomialGradient_affineSwap (G : MvPolynomial (Fin 2) ℂ) (p V : ComplexPlane) :
    polynomialGradient (affineSwap G) p.swap V.swap = polynomialGradient G p V := by
  change planePolynomialEval (MvPolynomial.pderiv 0 (affineSwap G)) p.swap * V.2 +
      planePolynomialEval (MvPolynomial.pderiv 1 (affineSwap G)) p.swap * V.1 =
    planePolynomialEval (MvPolynomial.pderiv 0 G) p * V.1 +
      planePolynomialEval (MvPolynomial.pderiv 1 G) p * V.2
  rw [partialX_affineSwap, partialY_affineSwap, add_comm]

end Nagata.Workers.W17

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_HomogeneousOrder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Homogeneous multiplicity in normal frames and swapped charts; Homogeneous smooth curve charts
-/

section

noncomputable section
namespace Nagata.Workers.W28
open scoped Topology

theorem normalizedCurvePoint_analyticAt
    (X : Fin 3 → ℂ → ℂ) (c : Fin 3) (z₀ : ℂ)
    (hX : ∀ i, AnalyticAt ℂ (X i) z₀) (hc : X c z₀ ≠ 0) :
    AnalyticAt ℂ (normalizedCurvePoint X c) z₀ :=
  ((hX (c.succAbove 0)).div (hX c) hc).prod
    ((hX (c.succAbove 1)).div (hX c) hc)

/-- The actual homogeneous curve equation implies the actual affine chart equation. -/
theorem normalizedCurvePoint_equation
    (G : MvPolynomial (Fin 3) ℂ) (k : ℕ) (hG : G.IsHomogeneous k)
    (X : Fin 3 → ℂ → ℂ) (c : Fin 3) (z : ℂ)
    (hc : X c z ≠ 0) (hzero : MvPolynomial.eval (fun a => X a z) G = 0) :
    planePolynomialEval (Nagata.W27.directChartHom c G) (normalizedCurvePoint X c z) = 0 := by
  let x : Fin 3 → ℂ := fun a => X a z
  let v : Fin 2 → ℂ := fun a => x (c.succAbove a) / x c
  let y : Fin 3 → ℂ := Fin.insertNth (α := fun _ : Fin 3 => ℂ) c 1 v
  have hy : (fun a => x c * y a) = x := by
    exact Nagata.Workers.W17.scaled_chart_vector c x hc
  have hh := Nagata.W16.homogeneous_eval_scale hG y (x c)
  rw [hy, hzero] at hh
  have hz : MvPolynomial.eval y G = 0 :=
    (mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero k hc)
  have he : planePolynomialEval (Nagata.W27.directChartHom c G) (normalizedCurvePoint X c z) =
      MvPolynomial.eval v (Nagata.W27.directChartHom c G) := by
    apply congrArg (fun a : Fin 2 → ℂ => MvPolynomial.eval a (Nagata.W27.directChartHom c G))
    funext a
    fin_cases a <;> rfl
  rw [he, Nagata.Workers.W17.eval_directChartHom]
  exact hz

/-- The homogeneous-to-affine equation holds on an actual neighborhood where
the chosen analytic homogeneous coordinate stays nonzero. -/
theorem normalizedCurvePoint_equation_locally
    (G : MvPolynomial (Fin 3) ℂ) (k : ℕ) (hG : G.IsHomogeneous k)
    (X : Fin 3 → ℂ → ℂ) (c : Fin 3) (z₀ : ℂ)
    (ha : ContinuousAt (X c) z₀) (hc : X c z₀ ≠ 0)
    (hzero : ∀ᶠ z in 𝓝 z₀, MvPolynomial.eval (fun a => X a z) G = 0) :
    ∀ᶠ z in 𝓝 z₀, planePolynomialEval (Nagata.W27.directChartHom c G)
      (normalizedCurvePoint X c z) = 0 := by
  filter_upwards [ha.eventually_ne hc, hzero] with z hcz hz
  exact normalizedCurvePoint_equation G k hG X c z hcz hz

end Nagata.Workers.W28

end
end

section

noncomputable section
namespace Nagata.Workers.W28
open scoped Topology BigOperators

theorem homogeneous_normal_frame_identity_plane
    (I : Finset ℕ) (j : ℕ → ℕ) (T : ℕ → MvPolynomial (Fin 3) ℂ)
    (d k : ℕ) (hhom : ∀ α ∈ I, (T α).IsHomogeneous (d-k*j α))
    (hbound : ∀ α ∈ I, k*j α ≤ d)
    (X : Fin 3 → ℂ → ℂ) (c : Fin 3) (z w : ℂ) (hc : X c z ≠ 0) :
    (∑ α ∈ I, w ^ j α * MvPolynomial.eval (fun a => X a z) (T α)) =
      (X c z)^d * ∑ α ∈ I, (w/(X c z)^k)^j α *
        planePolynomialEval (Nagata.W27.directChartHom c (T α)) (normalizedCurvePoint X c z) := by
  rw [Nagata.Workers.W17.normal_polynomial_frame_identity I j T d k hhom hbound c (fun a => X a z) hc w]
  congr 1
  apply Finset.sum_congr rfl
  intro α hα
  congr 1
  apply congrArg (fun v : Fin 2 → ℂ => MvPolynomial.eval v (Nagata.W27.directChartHom c (T α)))
  funext a
  fin_cases a <;> rfl

/-- Central normal order implies actual homogeneous polynomial order on an
analytic parametrized curve, with the exact variable degree-d frame factor. -/
theorem homogeneous_normal_order_of_central_order
    (I : Finset ℕ) (j : ℕ → ℕ) (T : ℕ → MvPolynomial (Fin 3) ℂ)
    (d k : ℕ) (hhom : ∀ α ∈ I, (T α).IsHomogeneous (d-k*j α))
    (hbound : ∀ α ∈ I, k*j α ≤ d)
    (G : MvPolynomial (Fin 3) ℂ) (hG : G.IsHomogeneous k)
    (X : Fin 3 → ℂ → ℂ) (c : Fin 3) (z₀ w₀ : ℂ)
    (hX : ∀ a, AnalyticAt ℂ (X a) z₀) (hc : X c z₀ ≠ 0)
    (hzero : ∀ᶠ z in 𝓝 z₀, MvPolynomial.eval (fun a => X a z) G = 0)
    (e : OpenPartialHomeomorph ComplexPlane ComplexPlane)
    (he : (e : ComplexPlane → ComplexPlane) = polynomialNormalCoordinates (Nagata.W27.directChartHom c G))
    (hsource : normalizedCurvePoint X c z₀ ∈ e.source) (m : ℕ)
    (horder : HasAnalyticOrderAtLeast (𝕜 := ℂ)
      (fun q : ComplexPlane => ∑ α ∈ I,
        q.2 ^ j α * planePolynomialEval (Nagata.W27.directChartHom c (T α)) (e.symm (q.1, 0)))
      ((normalizedCurvePoint X c z₀).1, w₀ / X c z₀ ^ k) m) :
    HasAnalyticOrderAtLeast (𝕜 := ℂ)
      (fun q : ComplexPlane => ∑ α ∈ I,
        q.2 ^ j α * MvPolynomial.eval (fun a => X a q.1) (T α)) (z₀, w₀) m := by
  have hp := normalizedCurvePoint_analyticAt X c z₀ hX hc
  have hcurve := normalizedCurvePoint_equation_locally G k hG X c z₀ (hX c).continuousAt hc hzero
  have h := parametric_frame_order_of_central_order I j
    (fun α => Nagata.W27.directChartHom c (T α)) (Nagata.W27.directChartHom c G)
    e he (normalizedCurvePoint X c) (X c) d k z₀ w₀ hp (hX c) hc hsource hcurve m horder
  apply h.congr
  have hne := (hX c).continuousAt.eventually_ne hc
  have hf : ContinuousAt (Prod.fst : ComplexPlane → ℂ) (z₀, w₀) := continuousAt_fst
  exact (hf.tendsto.eventually hne).mono fun q hq => by
    exact (homogeneous_normal_frame_identity_plane I j T d k hhom hbound X c q.1 q.2 hq).symm

end Nagata.Workers.W28

end
end

section

noncomputable section
namespace Nagata.Workers.W28
open scoped Topology BigOperators

/-- Swapping actual affine coordinates preserves analyticity of a curve. -/
theorem analyticAt_curve_swap (p : ℂ → ComplexPlane) (z₀ : ℂ)
    (hp : AnalyticAt ℂ p z₀) : AnalyticAt ℂ (fun z => (p z).swap) z₀ := by
  exact (((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (p z₀)).comp (f := p) hp).prod
    (((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (p z₀)).comp (f := p) hp)

/-- The alternative tangential coordinate changes neither the homogeneous
normal expression nor its variable frame and fiber weights. -/
theorem homogeneous_normal_order_of_swapped_central_order
    (I : Finset ℕ) (j : ℕ → ℕ) (T : ℕ → MvPolynomial (Fin 3) ℂ)
    (d k : ℕ) (hhom : ∀ α ∈ I, (T α).IsHomogeneous (d-k*j α))
    (hbound : ∀ α ∈ I, k*j α ≤ d)
    (G : MvPolynomial (Fin 3) ℂ) (hG : G.IsHomogeneous k)
    (X : Fin 3 → ℂ → ℂ) (c : Fin 3) (z₀ w₀ : ℂ)
    (hX : ∀ a, AnalyticAt ℂ (X a) z₀) (hc : X c z₀ ≠ 0)
    (hzero : ∀ᶠ z in 𝓝 z₀, MvPolynomial.eval (fun a => X a z) G = 0)
    (e : OpenPartialHomeomorph ComplexPlane ComplexPlane)
    (he : (e : ComplexPlane → ComplexPlane) = polynomialNormalCoordinates
      (Nagata.Workers.W17.affineSwap (Nagata.W27.directChartHom c G)))
    (hsource : (normalizedCurvePoint X c z₀).swap ∈ e.source) (m : ℕ)
    (horder : HasAnalyticOrderAtLeast (𝕜 := ℂ)
      (fun q : ComplexPlane => ∑ α ∈ I,
        q.2 ^ j α * planePolynomialEval
          (Nagata.Workers.W17.affineSwap (Nagata.W27.directChartHom c (T α))) (e.symm (q.1, 0)))
      ((normalizedCurvePoint X c z₀).2, w₀ / X c z₀ ^ k) m) :
    HasAnalyticOrderAtLeast (𝕜 := ℂ)
      (fun q : ComplexPlane => ∑ α ∈ I,
        q.2 ^ j α * MvPolynomial.eval (fun a => X a q.1) (T α)) (z₀, w₀) m := by
  have hp := analyticAt_curve_swap (normalizedCurvePoint X c) z₀
    (normalizedCurvePoint_analyticAt X c z₀ hX hc)
  have hcurve : ∀ᶠ z in 𝓝 z₀,
      planePolynomialEval (Nagata.Workers.W17.affineSwap (Nagata.W27.directChartHom c G))
        (normalizedCurvePoint X c z).swap = 0 := by
    simpa only [Nagata.Workers.W17.eval_affineSwap, Prod.swap_swap] using
      normalizedCurvePoint_equation_locally G k hG X c z₀ (hX c).continuousAt hc hzero
  have h := parametric_frame_order_of_central_order I j
    (fun α => Nagata.Workers.W17.affineSwap (Nagata.W27.directChartHom c (T α)))
    (Nagata.Workers.W17.affineSwap (Nagata.W27.directChartHom c G))
    e he (fun z => (normalizedCurvePoint X c z).swap) (X c) d k z₀ w₀
    hp (hX c) hc hsource hcurve m horder
  simp only [Nagata.Workers.W17.eval_affineSwap, Prod.swap_swap] at h
  apply h.congr
  have hne := (hX c).continuousAt.eventually_ne hc
  have hf : ContinuousAt (Prod.fst : ComplexPlane → ℂ) (z₀, w₀) := continuousAt_fst
  exact (hf.tendsto.eventually hne).mono fun q hq => by
    exact (homogeneous_normal_frame_identity_plane I j T d k hhom hbound X c q.1 q.2 hq).symm

end Nagata.Workers.W28

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_NormalSpecialization
attribute [-simp] _root_.OAI.Nagata.Workers.W17.affineCoordinateMotion_eval
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Homogeneous normal specialization for lines and smooth curves
-/

section

noncomputable section
namespace Nagata.Workers.W28
open scoped Topology BigOperators

/-- A nonzero actual normal partial makes the actual polynomial differential nonzero. -/
theorem polynomialGradient_ne_zero_of_partial
    (G : MvPolynomial (Fin 2) ℂ) (p : ComplexPlane)
    (hpartial : planePolynomialEval (MvPolynomial.pderiv 1 G) p ≠ 0) :
    polynomialGradient G p ≠ 0 := by
  intro h
  have hh := congrArg (fun L : ComplexPlane →L[ℂ] ℂ => L (0, 1)) h
  apply hpartial
  simpa [polynomialGradient] using hh

/-- Local normal specialization with its analytic chart and actual derivative
constructed from the polynomial and a nonzero actual normal partial. -/
theorem exists_normal_specialization_from_partial
    (I : Finset ℕ) (j : ℕ → ℕ) (R : ℕ → MvPolynomial (Fin 2) ℂ)
    (u : ℕ) (hmin : ∀ α ∈ I, u ≤ α + j α)
    (G : MvPolynomial (Fin 2) ℂ) (p V : ComplexPlane)
    (hp : planePolynomialEval G p = 0)
    (hpartial : planePolynomialEval (MvPolynomial.pderiv 1 G) p ≠ 0)
    (exceptional : Finset ℂ) (m : ℕ)
    (horders : ∀ᶠ s : ℂ in 𝓝 0, s ∉ exceptional →
      Nagata.AffineMultiplicity.orderAtLeast
        (fun i : Fin 2 => if i = 0 then (p + s • V).1 else (p + s • V).2)
        m (factoredPlaneFamily I j R G s)) :
    ∃ e : OpenPartialHomeomorph ComplexPlane ComplexPlane,
      (e : ComplexPlane → ComplexPlane) = polynomialNormalCoordinates G ∧
      p ∈ e.source ∧ AnalyticAt ℂ e.symm (e p) ∧
      ∀ n < m, iteratedFDeriv ℂ n
        (fun q : ComplexPlane =>
          ∑ α ∈ I.filter (fun α => α + j α = u),
            q.2 ^ j α * planePolynomialEval (R α) (e.symm (q.1, 0)))
        (p.1, polynomialGradient G p V) = 0 := by
  obtain ⟨e, he, hsource, hi⟩ := exists_analytic_normal_chart_of_partial_ne_zero G p hpartial
  have hi' : AnalyticAt ℂ e.symm (e p) := by simpa only [he] using hi
  refine ⟨e, he, hsource, hi', ?_⟩
  exact normal_specialization_central_jets I j R u hmin G e he
    (polynomialGradient G p) p V hsource hi' (planePolynomialEval_hasFDerivAt G p)
    hp exceptional m horders

end Nagata.Workers.W28

end
end

section

noncomputable section
namespace Nagata.Workers.W28
open scoped Topology BigOperators

/-- Actual moving plane-curve multiplicities imply actual homogeneous normal
polynomial order along an analytic parametrized homogeneous curve. Every local
normal chart, derivative, zero-parameter limit, and variable frame factor is
constructed by the checked bridge chain. -/
theorem homogeneous_normal_specialization
    (I : Finset ℕ) (j : ℕ → ℕ) (T : ℕ → MvPolynomial (Fin 3) ℂ)
    (u : ℕ) (hmin : ∀ α ∈ I, u ≤ α + j α)
    (d k : ℕ) (hhom : ∀ α ∈ I, (T α).IsHomogeneous (d-k*j α))
    (hbound : ∀ α ∈ I, k*j α ≤ d)
    (G : MvPolynomial (Fin 3) ℂ) (hG : G.IsHomogeneous k)
    (X : Fin 3 → ℂ → ℂ) (c : Fin 3) (z₀ w₀ : ℂ)
    (hX : ∀ a, AnalyticAt ℂ (X a) z₀) (hc : X c z₀ ≠ 0)
    (hzero : ∀ᶠ z in 𝓝 z₀, MvPolynomial.eval (fun a => X a z) G = 0)
    (hpartial : planePolynomialEval (MvPolynomial.pderiv 1 (Nagata.W27.directChartHom c G))
      (normalizedCurvePoint X c z₀) ≠ 0)
    (V : ComplexPlane)
    (hvelocity : polynomialGradient (Nagata.W27.directChartHom c G)
      (normalizedCurvePoint X c z₀) V = w₀ / X c z₀ ^ k)
    (exceptional : Finset ℂ) (m : ℕ)
    (horders : ∀ᶠ s : ℂ in 𝓝 0, s ∉ exceptional →
      Nagata.AffineMultiplicity.orderAtLeast
        (fun a : Fin 2 => if a = 0 then (normalizedCurvePoint X c z₀ + s • V).1
          else (normalizedCurvePoint X c z₀ + s • V).2)
        m (factoredPlaneFamily I j (fun α => Nagata.W27.directChartHom c (T α))
          (Nagata.W27.directChartHom c G) s)) :
    HasAnalyticOrderAtLeast (𝕜 := ℂ)
      (fun q : ComplexPlane => ∑ α ∈ I.filter (fun α => α + j α = u),
        q.2 ^ j α * MvPolynomial.eval (fun a => X a q.1) (T α)) (z₀, w₀) m := by
  let p := normalizedCurvePoint X c z₀
  let A := Nagata.W27.directChartHom c G
  let R : ℕ → MvPolynomial (Fin 2) ℂ := fun α => Nagata.W27.directChartHom c (T α)
  have hp : planePolynomialEval A p = 0 :=
    normalizedCurvePoint_equation G k hG X c z₀ hc hzero.self_of_nhds
  obtain ⟨e, he, hs, hi, hjets⟩ := exists_normal_specialization_from_partial
    I j R u hmin A p V hp hpartial exceptional m horders
  have hi' : AnalyticAt ℂ e.symm (p.1, 0) := by
    have hep : e p = (p.1, (0 : ℂ)) := by
      rw [he]
      change (p.1, planePolynomialEval A p) = (p.1, 0)
      rw [hp]
    rwa [hep] at hi
  have hcentral : HasAnalyticOrderAtLeast (𝕜 := ℂ)
      (fun q : ComplexPlane => ∑ α ∈ I.filter (fun α => α + j α = u),
        q.2 ^ j α * planePolynomialEval (R α) (e.symm (q.1, 0)))
      (p.1, w₀ / X c z₀ ^ k) m := by
    rw [← hvelocity]
    exact Nagata.Workers.W17.analytic_order_of_iteratedFDeriv_zero
      (central_expression_analyticAt I j R u e.symm p.1 (polynomialGradient A p V) hi') m hjets
  exact homogeneous_normal_order_of_central_order (I.filter (fun α => α + j α = u)) j T d k
    (fun α hα => hhom α (Finset.mem_filter.mp hα).1)
    (fun α hα => hbound α (Finset.mem_filter.mp hα).1) G hG X c z₀ w₀ hX hc hzero
    e he hs m hcentral

end Nagata.Workers.W28

end
end

section

noncomputable section
namespace Nagata.Workers.W28
open scoped Topology BigOperators

/-- The same actual homogeneous family and normal displacement specialize
when only the first affine partial is known nonzero. The proof swaps actual
polynomials, points and velocities, and restores the original frame expression. -/
theorem homogeneous_normal_specialization_of_partialX
    (I : Finset ℕ) (j : ℕ → ℕ) (T : ℕ → MvPolynomial (Fin 3) ℂ)
    (u : ℕ) (hmin : ∀ α ∈ I, u ≤ α + j α)
    (d k : ℕ) (hhom : ∀ α ∈ I, (T α).IsHomogeneous (d-k*j α))
    (hbound : ∀ α ∈ I, k*j α ≤ d)
    (G : MvPolynomial (Fin 3) ℂ) (hG : G.IsHomogeneous k)
    (X : Fin 3 → ℂ → ℂ) (c : Fin 3) (z₀ w₀ : ℂ)
    (hX : ∀ a, AnalyticAt ℂ (X a) z₀) (hc : X c z₀ ≠ 0)
    (hzero : ∀ᶠ z in 𝓝 z₀, MvPolynomial.eval (fun a => X a z) G = 0)
    (hpartial : planePolynomialEval (MvPolynomial.pderiv 0 (Nagata.W27.directChartHom c G))
      (normalizedCurvePoint X c z₀) ≠ 0)
    (V : ComplexPlane)
    (hvelocity : polynomialGradient (Nagata.W27.directChartHom c G)
      (normalizedCurvePoint X c z₀) V = w₀ / X c z₀ ^ k)
    (exceptional : Finset ℂ) (m : ℕ)
    (horders : ∀ᶠ s : ℂ in 𝓝 0, s ∉ exceptional →
      Nagata.AffineMultiplicity.orderAtLeast
        (fun a : Fin 2 => if a = 0 then (normalizedCurvePoint X c z₀ + s • V).1
          else (normalizedCurvePoint X c z₀ + s • V).2)
        m (factoredPlaneFamily I j (fun α => Nagata.W27.directChartHom c (T α))
          (Nagata.W27.directChartHom c G) s)) :
    HasAnalyticOrderAtLeast (𝕜 := ℂ)
      (fun q : ComplexPlane => ∑ α ∈ I.filter (fun α => α + j α = u),
        q.2 ^ j α * MvPolynomial.eval (fun a => X a q.1) (T α)) (z₀, w₀) m := by
  let p := normalizedCurvePoint X c z₀
  let A := Nagata.W27.directChartHom c G
  let R : ℕ → MvPolynomial (Fin 2) ℂ := fun α => Nagata.W27.directChartHom c (T α)
  have hp : planePolynomialEval A p = 0 :=
    normalizedCurvePoint_equation G k hG X c z₀ hc hzero.self_of_nhds
  have hps : planePolynomialEval (Nagata.Workers.W17.affineSwap A) p.swap = 0 := by
    simpa only [Nagata.Workers.W17.eval_affineSwap, Prod.swap_swap] using hp
  have hpartialS : planePolynomialEval
      (MvPolynomial.pderiv 1 (Nagata.Workers.W17.affineSwap A)) p.swap ≠ 0 := by
    rwa [Nagata.Workers.W17.partialY_affineSwap]
  have hvelocityS : polynomialGradient (Nagata.Workers.W17.affineSwap A) p.swap V.swap =
      w₀ / X c z₀ ^ k := by
    rw [Nagata.Workers.W17.polynomialGradient_affineSwap]
    exact hvelocity
  have hordersS : ∀ᶠ s : ℂ in 𝓝 0, s ∉ exceptional →
      Nagata.AffineMultiplicity.orderAtLeast
        (fun a : Fin 2 => if a = 0 then (p.swap + s • V.swap).1 else (p.swap + s • V.swap).2)
        m (factoredPlaneFamily I j (fun α => Nagata.Workers.W17.affineSwap (R α))
          (Nagata.Workers.W17.affineSwap A) s) := by
    filter_upwards [horders] with s hs hex
    rw [← Nagata.Workers.W17.affineSwap_factoredPlaneFamily]
    exact (Nagata.Workers.W17.order_affineSwap_iff
      (factoredPlaneFamily I j R A s) (p + s • V) m).mpr (hs hex)
  obtain ⟨e, he, hs, hi, hjets⟩ := exists_normal_specialization_from_partial
    I j (fun α => Nagata.Workers.W17.affineSwap (R α)) u hmin
    (Nagata.Workers.W17.affineSwap A) p.swap V.swap hps hpartialS exceptional m hordersS
  have hi' : AnalyticAt ℂ e.symm (p.2, 0) := by
    have hep : e p.swap = (p.2, (0 : ℂ)) := by
      rw [he]
      change (p.2, planePolynomialEval (Nagata.Workers.W17.affineSwap A) p.swap) = (p.2, 0)
      rw [hps]
    rwa [hep] at hi
  have hcentral : HasAnalyticOrderAtLeast (𝕜 := ℂ)
      (fun q : ComplexPlane => ∑ α ∈ I.filter (fun α => α + j α = u),
        q.2 ^ j α * planePolynomialEval (Nagata.Workers.W17.affineSwap (R α)) (e.symm (q.1, 0)))
      (p.2, w₀ / X c z₀ ^ k) m := by
    rw [← hvelocityS]
    exact Nagata.Workers.W17.analytic_order_of_iteratedFDeriv_zero
      (central_expression_analyticAt I j (fun α => Nagata.Workers.W17.affineSwap (R α)) u e.symm
        p.2 (polynomialGradient (Nagata.Workers.W17.affineSwap A) p.swap V.swap) hi') m hjets
  exact homogeneous_normal_order_of_swapped_central_order (I.filter (fun α => α + j α = u)) j T d k
    (fun α hα => hhom α (Finset.mem_filter.mp hα).1)
    (fun α hα => hbound α (Finset.mem_filter.mp hα).1) G hG X c z₀ w₀ hX hc hzero
    e he hs m hcentral

end Nagata.Workers.W28

end
end

section

noncomputable section
namespace Nagata.Workers.W28
open scoped Topology BigOperators

/-- The actual polynomial differential is nonzero exactly when at least one
of its two actual coordinate partials is nonzero. -/
theorem polynomialGradient_ne_zero_iff_partials
    (G : MvPolynomial (Fin 2) ℂ) (p : ComplexPlane) :
    polynomialGradient G p ≠ 0 ↔
      planePolynomialEval (MvPolynomial.pderiv 0 G) p ≠ 0 ∨
      planePolynomialEval (MvPolynomial.pderiv 1 G) p ≠ 0 := by
  constructor
  · intro h
    by_cases h0 : planePolynomialEval (MvPolynomial.pderiv 0 G) p ≠ 0
    · exact Or.inl h0
    · right
      intro h1
      apply h
      apply ContinuousLinearMap.ext
      intro z
      simp [polynomialGradient, not_ne_iff.mp h0, h1]
  · intro h
    rcases h with h0 | h1
    · intro hz
      have hh := congrArg (fun L : ComplexPlane →L[ℂ] ℂ => L (1, 0)) hz
      apply h0
      simpa [polynomialGradient] using hh
    · exact polynomialGradient_ne_zero_of_partial G p h1

/-- Both genuine smooth affine directions lead to the same actual normal
polynomial, same original moving family and same homogeneous frame scaling. -/
theorem homogeneous_normal_specialization_of_gradient
    (I : Finset ℕ) (j : ℕ → ℕ) (T : ℕ → MvPolynomial (Fin 3) ℂ)
    (u : ℕ) (hmin : ∀ α ∈ I, u ≤ α + j α)
    (d k : ℕ) (hhom : ∀ α ∈ I, (T α).IsHomogeneous (d-k*j α))
    (hbound : ∀ α ∈ I, k*j α ≤ d)
    (G : MvPolynomial (Fin 3) ℂ) (hG : G.IsHomogeneous k)
    (X : Fin 3 → ℂ → ℂ) (c : Fin 3) (z₀ w₀ : ℂ)
    (hX : ∀ a, AnalyticAt ℂ (X a) z₀) (hc : X c z₀ ≠ 0)
    (hzero : ∀ᶠ z in 𝓝 z₀, MvPolynomial.eval (fun a => X a z) G = 0)
    (hgradient : planePolynomialEval (MvPolynomial.pderiv 0 (Nagata.W27.directChartHom c G))
      (normalizedCurvePoint X c z₀) ≠ 0 ∨
      planePolynomialEval (MvPolynomial.pderiv 1 (Nagata.W27.directChartHom c G))
      (normalizedCurvePoint X c z₀) ≠ 0)
    (V : ComplexPlane)
    (hvelocity : polynomialGradient (Nagata.W27.directChartHom c G)
      (normalizedCurvePoint X c z₀) V = w₀ / X c z₀ ^ k)
    (exceptional : Finset ℂ) (m : ℕ)
    (horders : ∀ᶠ s : ℂ in 𝓝 0, s ∉ exceptional →
      Nagata.AffineMultiplicity.orderAtLeast
        (fun a : Fin 2 => if a = 0 then (normalizedCurvePoint X c z₀ + s • V).1
          else (normalizedCurvePoint X c z₀ + s • V).2)
        m (factoredPlaneFamily I j (fun α => Nagata.W27.directChartHom c (T α))
          (Nagata.W27.directChartHom c G) s)) :
    HasAnalyticOrderAtLeast (𝕜 := ℂ)
      (fun q : ComplexPlane => ∑ α ∈ I.filter (fun α => α + j α = u),
        q.2 ^ j α * MvPolynomial.eval (fun a => X a q.1) (T α)) (z₀, w₀) m := by
  rcases hgradient with h0 | h1
  · exact homogeneous_normal_specialization_of_partialX I j T u hmin d k hhom hbound
      G hG X c z₀ w₀ hX hc hzero h0 V hvelocity exceptional m horders
  · exact homogeneous_normal_specialization I j T u hmin d k hhom hbound
      G hG X c z₀ w₀ hX hc hzero h1 V hvelocity exceptional m horders

/-- The source smoothness input is the actual nonzero polynomial differential,
with no fixed partial direction or analytic normal chart supplied as a hypothesis. -/
theorem homogeneous_normal_specialization_of_nonzero_differential
    (I : Finset ℕ) (j : ℕ → ℕ) (T : ℕ → MvPolynomial (Fin 3) ℂ)
    (u : ℕ) (hmin : ∀ α ∈ I, u ≤ α + j α)
    (d k : ℕ) (hhom : ∀ α ∈ I, (T α).IsHomogeneous (d-k*j α))
    (hbound : ∀ α ∈ I, k*j α ≤ d)
    (G : MvPolynomial (Fin 3) ℂ) (hG : G.IsHomogeneous k)
    (X : Fin 3 → ℂ → ℂ) (c : Fin 3) (z₀ w₀ : ℂ)
    (hX : ∀ a, AnalyticAt ℂ (X a) z₀) (hc : X c z₀ ≠ 0)
    (hzero : ∀ᶠ z in 𝓝 z₀, MvPolynomial.eval (fun a => X a z) G = 0)
    (hdifferential : polynomialGradient (Nagata.W27.directChartHom c G)
      (normalizedCurvePoint X c z₀) ≠ 0)
    (V : ComplexPlane)
    (hvelocity : polynomialGradient (Nagata.W27.directChartHom c G)
      (normalizedCurvePoint X c z₀) V = w₀ / X c z₀ ^ k)
    (exceptional : Finset ℂ) (m : ℕ)
    (horders : ∀ᶠ s : ℂ in 𝓝 0, s ∉ exceptional →
      Nagata.AffineMultiplicity.orderAtLeast
        (fun a : Fin 2 => if a = 0 then (normalizedCurvePoint X c z₀ + s • V).1
          else (normalizedCurvePoint X c z₀ + s • V).2)
        m (factoredPlaneFamily I j (fun α => Nagata.W27.directChartHom c (T α))
          (Nagata.W27.directChartHom c G) s)) :
    HasAnalyticOrderAtLeast (𝕜 := ℂ)
      (fun q : ComplexPlane => ∑ α ∈ I.filter (fun α => α + j α = u),
        q.2 ^ j α * MvPolynomial.eval (fun a => X a q.1) (T α)) (z₀, w₀) m := by
  exact homogeneous_normal_specialization_of_gradient I j T u hmin d k hhom hbound
    G hG X c z₀ w₀ hX hc hzero
    ((polynomialGradient_ne_zero_iff_partials _ _).mp hdifferential)
    V hvelocity exceptional m horders

end Nagata.Workers.W28

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_ChartGradients
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Direct and normalized gradients in smooth cubic charts
-/

section

noncomputable section
namespace Nagata.Workers.W25
open scoped BigOperators

/-- The affine partial derivative is the dehomogenized surviving ambient partial. -/
theorem pderiv_directChartHom (c : Fin 3) (G : MvPolynomial (Fin 3) ℂ) (i : Fin 2) :
    MvPolynomial.pderiv i (Nagata.W27.directChartHom c G) =
      Nagata.W27.directChartHom c (MvPolynomial.pderiv (c.succAbove i) G) := by
  classical
  let f := Fin.insertNth (α := fun _ : Fin 3 => MvPolynomial (Fin 2) ℂ) c 1 MvPolynomial.X
  have hderiv (j : Fin 3) : MvPolynomial.pderiv i (f j) =
      if j = c.succAbove i then 1 else 0 := by
    by_cases hj : j = c
    · subst j
      simp [f]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      simp [f, MvPolynomial.pderiv_X, Pi.single_apply, eq_comm]
  change MvPolynomial.pderiv i (MvPolynomial.eval₂ MvPolynomial.C f G) =
    MvPolynomial.eval₂ MvPolynomial.C f (MvPolynomial.pderiv (c.succAbove i) G)
  rw [Nagata.Workers.W14.pderiv_polynomial_substitution]
  simp_rw [hderiv, mul_ite, mul_one, mul_zero]
  simp

/-- Exact derivative scaling between a cone representative and its normalized chart. -/
theorem eval_pderiv_directChartHom_scale {G : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hG : G.IsHomogeneous d) (c : Fin 3) (x : Fin 3 → ℂ) (hc : x c ≠ 0) (i : Fin 2) :
    MvPolynomial.eval x (MvPolynomial.pderiv (c.succAbove i) G) =
      (x c) ^ (d - 1) * MvPolynomial.eval (fun j => x (c.succAbove j) / x c)
        (MvPolynomial.pderiv i (Nagata.W27.directChartHom c G)) := by
  rw [pderiv_directChartHom, Nagata.Workers.W17.eval_directChartHom]
  have hscale := Nagata.W16.homogeneous_eval_scale (hG.pderiv (i := c.succAbove i))
    (Fin.insertNth (α := fun _ : Fin 3 => ℂ) c 1 (fun j => x (c.succAbove j) / x c)) (x c)
  have hnorm : (fun a => x c * Fin.insertNth (α := fun _ : Fin 3 => ℂ) c 1
      (fun j => x (c.succAbove j) / x c) a) = x :=
    Nagata.Workers.W17.scaled_chart_vector c x hc
  rw [hnorm] at hscale
  exact hscale

/-- Every projective affine chart containing a nonsingular point has a nonzero
ordinary two-coordinate affine gradient. Euler's identity rules out the omitted
ambient partial being the only nonzero derivative. -/
theorem exists_nonzero_pderiv_directChartHom {G : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hG : G.IsHomogeneous d) (c : Fin 3) (x : Fin 3 → ℂ)
    (hc : x c ≠ 0) (hzero : MvPolynomial.eval x G = 0)
    (hgrad : ∃ j : Fin 3, MvPolynomial.eval x (MvPolynomial.pderiv j G) ≠ 0) :
    ∃ i : Fin 2, MvPolynomial.eval (fun j => x (c.succAbove j) / x c)
      (MvPolynomial.pderiv i (Nagata.W27.directChartHom c G)) ≠ 0 := by
  classical
  by_contra h
  have haff (i : Fin 2) : MvPolynomial.eval (fun j => x (c.succAbove j) / x c)
      (MvPolynomial.pderiv i (Nagata.W27.directChartHom c G)) = 0 := by
    by_contra hi
    exact h ⟨i, hi⟩
  have hamb (i : Fin 2) : MvPolynomial.eval x (MvPolynomial.pderiv (c.succAbove i) G) = 0 := by
    rw [eval_pderiv_directChartHom_scale hG c x hc i, haff, mul_zero]
  have heuler := congrArg (MvPolynomial.eval x) hG.sum_X_mul_pderiv
  simp only [map_sum, map_mul, MvPolynomial.eval_X, map_nsmul, hzero, nsmul_zero] at heuler
  have hsum : (∑ j : Fin 3, x j * MvPolynomial.eval x (MvPolynomial.pderiv j G)) =
      x c * MvPolynomial.eval x (MvPolynomial.pderiv c G) := by
    apply Finset.sum_eq_single c
    · intro j _ hj
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
      rw [hamb, mul_zero]
    · simp
  have hcderiv : MvPolynomial.eval x (MvPolynomial.pderiv c G) = 0 :=
    (mul_eq_zero.mp (hsum.symm.trans heuler)).resolve_left hc
  obtain ⟨j, hj⟩ := hgrad
  by_cases hjc : j = c
  · subst j
    exact hj hcderiv
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjc
    exact hj (hamb i)

end Nagata.Workers.W25

end
end

section

namespace Nagata.Workers.W25
open Nagata.Workers.W28

theorem planePolynomialEval_normalizedCurvePoint (P : MvPolynomial (Fin 2) ℂ)
    (X : Fin 3 → ℂ → ℂ) (c : Fin 3) (z : ℂ) :
    planePolynomialEval P (normalizedCurvePoint X c z) =
      MvPolynomial.eval (fun i => X (c.succAbove i) z / X c z) P := by
  apply congrArg (fun v : Fin 2 → ℂ => MvPolynomial.eval v P)
  funext i
  fin_cases i <;> rfl

/-- Every containing direct chart satisfies the exact smoothness input to the
coordinate-independent normal-polynomial construction. -/
theorem normalizedCurvePoint_gradient_ne_zero
    {G : MvPolynomial (Fin 3) ℂ} {d : ℕ} (hG : G.IsHomogeneous d)
    (c : Fin 3) (X : Fin 3 → ℂ → ℂ) (z : ℂ) (hc : X c z ≠ 0)
    (hzero : MvPolynomial.eval (fun j => X j z) G = 0)
    (hgrad : ∃ j : Fin 3, MvPolynomial.eval (fun i => X i z) (MvPolynomial.pderiv j G) ≠ 0) :
    polynomialGradient (Nagata.W27.directChartHom c G) (normalizedCurvePoint X c z) ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_nonzero_pderiv_directChartHom hG c (fun j => X j z) hc hzero hgrad
  apply (polynomialGradient_ne_zero_iff_partials _ _).mpr
  fin_cases i
  · left
    rwa [planePolynomialEval_normalizedCurvePoint]
  · right
    rwa [planePolynomialEval_normalizedCurvePoint]

end Nagata.Workers.W25

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_CoefficientBlocks
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Parameterized coefficient blocks, their bases, evaluation, and interpolation
-/

section

/-! Exact multiplier identities in the manuscript's fixed covering-space frames.
These are equalities of the displayed complex scalars, without replacing bundles
by other isomorphic multiplier presentations. -/
noncomputable section
namespace Nagata.Workers.W10
open Nagata.CoefficientSpaces Nagata.FiniteExponents

theorem tauPower_ne_zero {τ : ℝ} (hτ : 0 < τ) (s : ℝ) : tauPower τ s ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.rpow_pos_of_pos hτ s))

end Nagata.Workers.W10

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_Rows
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
attribute [-simp] _root_.OAI.Nagata.Workers.W17.affineCoordinateMotion_eval
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Integer and complex rows, slices, and exponent interpolation; Ordered integer rows of finite sets
-/

section

/-! Both nonzero-partial branches realize arbitrary normal displacements for
the actual two-variable polynomial equation. No preferred partial is required. -/
noncomputable section
namespace Nagata.W29
open Nagata.Workers.W28

theorem affinePolynomialGradient_surjective (G : MvPolynomial (Fin 2) ℂ)
    (p : ComplexPlane)
    (hgradient : planePolynomialEval (MvPolynomial.pderiv 0 G) p ≠ 0 ∨
      planePolynomialEval (MvPolynomial.pderiv 1 G) p ≠ 0) :
    Function.Surjective (polynomialGradient G p) := by
  apply Nagata.Workers.W14.nonzero_linearFunctional_surjective
    (polynomialGradient G p).toLinearMap
  intro hz
  rcases hgradient with h0 | h1
  · have h := LinearMap.congr_fun hz (1, 0)
    apply h0
    simpa [polynomialGradient] using h
  · have h := LinearMap.congr_fun hz (0, 1)
    apply h1
    simpa [polynomialGradient] using h

end Nagata.W29

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_SectionOrder
attribute [-simp] _root_.OAI.Nagata.W06.TorusConfiguration.sourceCoordinateSections_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Local, orbit, and marked order of normal polynomial sections
-/

section

namespace Nagata.CoefficientSpaces
open Nagata.Workers.W28

/-- The actual exponential coordinate expression inherits genuine Taylor order
by analytic substitution in both base and fibre coordinates. -/
theorem localScalar_order_of_cover_order {τ γL γP : ℂ} {d : ℤ} {m : ℕ} {P : ℂ → ℂ}
    (F : Nagata.W20.ActualSection τ γL γP d m P) (z₀ ξ : ℂ)
    (horder : HasAnalyticOrderAtLeast (𝕜 := ℂ)
      (fun y : ℂ × ℂ => scalarExpression F.val y.1 y.2) (z₀ * Complex.exp ξ, 1) m) :
    HasAnalyticOrderAtLeast (𝕜 := ℂ)
      (fun y : ℂ × ℂ => Nagata.W20.localScalar F z₀ y.1 y.2) (ξ, 0) m := by
  have hmap : AnalyticAt ℂ
      (fun y : ℂ × ℂ => (z₀ * Complex.exp y.1, Complex.exp y.2)) (ξ, 0) := by
    have hf := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (ξ, 0)
    have hs := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (ξ, 0)
    exact (analyticAt_const.mul hf.cexp').prod hs.cexp'
  have hp : HasAnalyticOrderAtLeast (𝕜 := ℂ)
      (fun y : ℂ × ℂ => scalarExpression F.val y.1 y.2)
      (z₀ * Complex.exp ξ, Complex.exp 0) m := by
    simpa only [Complex.exp_zero] using horder
  exact hp.comp (f := fun y : ℂ × ℂ => (z₀ * Complex.exp y.1, Complex.exp y.2)) hmap

end Nagata.CoefficientSpaces

end

section

namespace Nagata.CoefficientSpaces
open Nagata.Workers.W17 Nagata.Workers.W28 Filter Topology

/-- Coefficientwise global restriction preserves precisely the genuine local
Taylor order at every point of the punctured covering surface. -/
theorem restrictedNormalPolynomial_order_iff {σ : Type*} (X : σ → ℂ → ℂ)
    (F : Polynomial (MvPolynomial σ ℂ)) (x : ℂ × ℂ) (hx : x.1 ≠ 0) (m : ℕ) :
    HasAnalyticOrderAtLeast (𝕜 := ℂ)
      (fun y : ℂ × ℂ => scalarExpression (restrictedNormalPolynomial X F) y.1 y.2) x m ↔
      HasAnalyticOrderAtLeast (𝕜 := ℂ) (ambientNormalScalar X F) x m := by
  have he : (fun y : ℂ × ℂ => scalarExpression (restrictedNormalPolynomial X F) y.1 y.2)
      =ᶠ[𝓝 x] ambientNormalScalar X F := by
    filter_upwards [continuousAt_fst.eventually_ne hx] with y hy
    exact restrictedNormalPolynomial_scalarExpression X F y.1 y.2 hy
  exact ⟨fun h => h.congr he, fun h => h.congr he.symm⟩

end Nagata.CoefficientSpaces

end

section

namespace Nagata.CoefficientSpaces
open Filter Topology

/-- Ordinary analytic order is invariant under the actual period multiplier. -/
theorem automorphic_order_period {τ γ : ℂ} {n : ℤ}
    (hτ : τ ≠ 0) (hγ : γ ≠ 0)
    (f : Nagata.W08.automorphicSections τ n γ) {z : ℂ} (hz : z ≠ 0) :
    analyticOrderAt f.val (τ * z) = analyticOrderAt f.val z := by
  have hscale : AnalyticAt ℂ (fun w : ℂ => τ * w) z := by fun_prop
  have hd : deriv (fun w : ℂ => τ * w) z ≠ 0 := by
    have he : deriv (fun w : ℂ => τ * w) z = τ := by
       simp
    rw [he]
    exact hτ
  have hu : AnalyticAt ℂ (fun w : ℂ => γ * w ^ (-n)) z :=
    analyticAt_const.mul (analyticAt_id.zpow hz)
  have hu0 : γ * z ^ (-n) ≠ 0 := mul_ne_zero hγ (zpow_ne_zero _ hz)
  have he : (f.val ∘ fun w : ℂ => τ * w) =ᶠ[𝓝 z]
      (fun w : ℂ => γ * w ^ (-n)) * f.val := by
    filter_upwards [isOpen_ne_fun continuous_id continuous_const |>.mem_nhds hz] with w hw
    exact f.property.2.2 w hw
  rw [← analyticOrderAt_comp_of_deriv_ne_zero hscale hd, analyticOrderAt_congr he,
    analyticOrderAt_mul hu (Nagata.W08.automorphicSection_analyticAt f hz),
    hu.analyticOrderAt_eq_zero.mpr hu0, zero_add]

/-- The same order holds at every representative of a marked period orbit. -/
theorem automorphic_order_orbit {τ γ : ℂ} {n : ℤ}
    (hτ : τ ≠ 0) (hγ : γ ≠ 0)
    (f : Nagata.W08.automorphicSections τ n γ) {a : ℂ} (ha : a ≠ 0) (k : ℤ) :
    analyticOrderAt f.val (a * τ ^ k) = analyticOrderAt f.val a := by
  have hstep (l : ℤ) : analyticOrderAt f.val (a * τ ^ (l + 1)) =
      analyticOrderAt f.val (a * τ ^ l) := by
    rw [zpow_add₀ hτ]
    simpa only [zpow_one, mul_assoc, mul_left_comm, mul_comm] using
      automorphic_order_period hτ hγ f (mul_ne_zero ha (zpow_ne_zero _ hτ))
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => exact (hstep k).trans ih
  | pred k ih =>
      have hs := hstep (-(k : ℤ) - 1)
      convert hs.symm.trans (by simpa using ih) using 1
      all_goals try with_reducible_and_instances rfl

end Nagata.CoefficientSpaces

end

section

namespace Nagata.CoefficientSpaces
open scoped BigOperators

/-- The exact multiplier of the actual nine-factor section is the fixed source
scalar, retaining the odd sign and the sum of marked exponents. -/
theorem rayMarkedMultiplier {τ : ℝ} (hτ : 0 < τ) (ξ : Fin 9 → ℝ) :
    (∏ i, -((τ ^ ξ i : ℝ) : ℂ)) =
      -Nagata.Workers.W10.tauPower τ (∑ i, ξ i) := by
  rw [Finset.prod_neg]
  norm_num
  rw [Nagata.Workers.W10.tauPower, Real.rpow_sum_of_pos hτ, Complex.ofReal_prod]

end Nagata.CoefficientSpaces

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_CoefficientTransforms
attribute [-simp] _root_.OAI.Nagata.W06.TorusConfiguration.sourceCoordinateSections_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Coefficient and polynomial transforms for marked normal polynomials
-/

section

namespace Nagata.CoefficientSpaces

/-- The coefficient operation in Pi^-m F(Pi*v), with its exact algebraic
identity valid even at the zeros of Pi. -/
theorem exists_transformed_coefficient {τ L Q : ℂ}
    (hτ : τ ≠ 0) (hL : L ≠ 0) (hQ : Q ≠ 0) (d : ℤ) (m j : ℕ)
    (P : Nagata.W08.automorphicSections τ 9 Q)
    (f : Nagata.W08.automorphicSections τ (3 * (d - 3 * (j : ℤ)))
      (L ^ (d - 3 * (j : ℤ))))
    (hzero : j ≤ m → ∀ z ≠ 0, P.val z = 0 → deriv P.val z ≠ 0 ∧
      ((m - j : ℕ) : ℕ∞) ≤ analyticOrderAt f.val z) :
    ∃ g ∈ coefficientSpace τ L Q d (m : ℤ) (j : ℤ) P.val,
      ∀ z ≠ 0, P.val z ^ m * g z = P.val z ^ j * f.val z := by
  by_cases hj : j ≤ m
  · have hjZ : (j : ℤ) ≤ (m : ℤ) := by exact_mod_cast hj
    have he : ((m : ℤ) - (j : ℤ)).toNat = m - j := by omega
    obtain ⟨g, hg, hf⟩ := exists_low_holomorphic_coefficient hτ hL hQ d (m : ℤ)
      (j : ℤ) hjZ P f (by simpa only [he] using hzero hj)
    refine ⟨g, hg, ?_⟩
    intro z hz
    rw [hf z hz, he, ← mul_assoc, ← pow_add]
    rw [Nat.add_sub_of_le hj]
  · have hjZ : (m : ℤ) < (j : ℤ) := by exact_mod_cast (lt_of_not_ge hj)
    have he : ((j : ℤ) - (m : ℤ)).toNat = j - m := by omega
    refine ⟨multiplyPower P.val (j - m) f.val, ?_, ?_⟩
    · apply (mem_coefficientSpace_second hjZ).mpr
      exact ⟨f.val, f.property, by rw [he]⟩
    · intro z hz
      change P.val z ^ m * (P.val z ^ (j - m) * f.val z) = P.val z ^ j * f.val z
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt (lt_of_not_ge hj))]

/-- The weighted coefficient identity cannot turn a genuine nonzero original
section into the zero coefficient. -/
theorem transformed_coefficient_nonzero {τ L Q : ℂ} (d : ℤ) (m j : ℕ)
    (P : Nagata.W08.automorphicSections τ 9 Q)
    (hPfin : ∀ z ≠ 0, analyticOrderAt P.val z ≠ ⊤)
    (f : Nagata.W08.automorphicSections τ (3 * (d - 3 * (j : ℤ)))
      (L ^ (d - 3 * (j : ℤ)))) (g : ℂ → ℂ)
    (hfactor : ∀ z ≠ 0, P.val z ^ m * g z = P.val z ^ j * f.val z)
    (hf : f ≠ 0) : g ≠ 0 := by
  intro hg
  apply hf
  apply multiplySection_injective τ (L ^ (d - 3 * (j : ℤ)))
    (3 * (d - 3 * (j : ℤ))) P.val j
    (Nagata.W08.automorphicSection_analyticOnNhd P) hPfin
  funext z
  change P.val z ^ j * f.val z = P.val z ^ j * 0
  by_cases hz : z = 0
  · subst z
    rw [f.property.1]
  · rw [← hfactor z hz, hg]
    simp

end Nagata.CoefficientSpaces

end

section

namespace Nagata.CoefficientSpaces
open scoped BigOperators

theorem exists_transformed_polynomial {τ L Q : ℂ}
    (hτ : τ ≠ 0) (hL : L ≠ 0) (hQ : Q ≠ 0) (d : ℤ) (m : ℕ)
    (P : Nagata.W08.automorphicSections τ 9 Q)
    (hPsimple : ∀ z ≠ 0, P.val z = 0 → deriv P.val z ≠ 0)
    (F : Polynomial (ℂ → ℂ))
    (hbound : ∀ j : ℕ, (d / 3).toNat < j → F.coeff j = 0)
    (hsource : ∀ j : ℕ, F.coeff j ∈ Nagata.W08.automorphicSections τ
      (3 * (d - 3 * (j : ℤ))) (L ^ (d - 3 * (j : ℤ))))
    (hzero : ∀ j : ℕ, j ≤ (d / 3).toNat → j ≤ m → ∀ z ≠ 0,
      P.val z = 0 → ((m - j : ℕ) : ℕ∞) ≤ analyticOrderAt (F.coeff j) z) :
    ∃ G : polynomialSections τ L Q d (m : ℤ) P.val,
      (∀ j : ℕ, ∀ z ≠ 0, P.val z ^ m * G.val.coeff j z =
        P.val z ^ j * F.coeff j z) ∧ (F ≠ 0 → G ≠ 0) := by
  classical
  let N := (d / 3).toNat
  have hex : ∀ j : Fin (N + 1), ∃ g ∈ coefficientSpace τ L Q d (m : ℤ) (j.val : ℤ) P.val,
      ∀ z ≠ 0, P.val z ^ m * g z = P.val z ^ j.val * F.coeff j.val z := by
    intro j
    exact exists_transformed_coefficient hτ hL hQ d m j.val P
      ⟨F.coeff j.val, hsource j.val⟩ (fun hj z hz hPz =>
        ⟨hPsimple z hz hPz, hzero j.val (Nat.le_of_lt_succ j.isLt) hj z hz hPz⟩)
  choose g hg hfactor using hex
  let c : (j : Fin (N + 1)) → coefficientSpace τ L Q d (m : ℤ) (j.val : ℤ) P.val :=
    fun j => ⟨g j, hg j⟩
  let e := Nagata.Workers.W10.polynomialSectionCoordinates τ L Q d (m : ℤ) P.val
  let G := e.symm c
  have hcoeff (j : Fin (N + 1)) : G.val.coeff j.val = g j := by
    have hh := congrArg (fun v => (v j).val) (e.apply_symm_apply c)
    exact hh
  have hfact : ∀ j : ℕ, ∀ z ≠ 0, P.val z ^ m * G.val.coeff j z =
      P.val z ^ j * F.coeff j z := by
    intro j z hz
    by_cases hj : j ≤ N
    · let ji : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
      rw [hcoeff ji]
      exact hfactor ji z hz
    · have hj' : N < j := lt_of_not_ge hj
      rw [G.property.1 j hj', hbound j hj']
      simp
  refine ⟨G, hfact, ?_⟩
  intro hF hG
  apply hF
  apply Polynomial.ext
  intro j
  by_cases hj : j ≤ N
  · by_contra hfj
    let f : Nagata.W08.automorphicSections τ (3 * (d - 3 * (j : ℤ)))
        (L ^ (d - 3 * (j : ℤ))) := ⟨F.coeff j, hsource j⟩
    have hf : f ≠ 0 := by
      intro hf0
      apply hfj
      exact congrArg Subtype.val hf0
    have hPfin : ∀ z ≠ 0, analyticOrderAt P.val z ≠ ⊤ := by
      intro z hz
      have hp := Nagata.W08.automorphicSection_analyticAt P hz
      by_cases hPz : P.val z = 0
      · rw [hp.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hPz (hPsimple z hz hPz)]
        simp
      · rw [hp.analyticOrderAt_eq_zero.mpr hPz]
        simp
    have hg := transformed_coefficient_nonzero d m j P hPfin f (G.val.coeff j)
      (hfact j) hf
    apply hg
    have hGval := congrArg Subtype.val hG
    rw [hGval]
    rfl
  · exact hbound j (lt_of_not_ge hj)

/-- Scalar evaluation may be taken over the common finite degree range. -/
theorem scalarExpression_eq_range (F : Polynomial (ℂ → ℂ)) (N : ℕ)
    (hbound : ∀ j, N < j → F.coeff j = 0) (z v : ℂ) :
    scalarExpression F z v = ∑ j ∈ Finset.range (N + 1), F.coeff j z * v ^ j := by
  apply Polynomial.sum_eq_of_subset
  · intro j
    simp
  · intro j hj
    apply Finset.mem_range.mpr
    have hne := Polynomial.mem_support_iff.mp hj
    by_contra h
    exact hne (hbound j (by omega))

/-- The coefficient identities are the manuscript's actual local scalar
substitution identity, not merely a matrix or an abstract coefficient model. -/
theorem scalarExpression_transform (F G : Polynomial (ℂ → ℂ)) (N m : ℕ)
    (hF : ∀ j, N < j → F.coeff j = 0) (hG : ∀ j, N < j → G.coeff j = 0)
    (P : ℂ → ℂ) (z v : ℂ)
    (hfactor : ∀ j, P z ^ m * G.coeff j z = P z ^ j * F.coeff j z) :
    P z ^ m * scalarExpression G z v = scalarExpression F z (P z * v) := by
  rw [scalarExpression_eq_range G N hG, scalarExpression_eq_range F N hF,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← mul_assoc, hfactor j, mul_pow]
  ring

end Nagata.CoefficientSpaces

end

section

namespace Nagata.CoefficientSpaces
open scoped BigOperators

/-- Nine ordinary numerator-order conditions suffice: period automorphy propagates
orders to the complete divisor, and the genuine theta product supplies simplicity. -/
theorem exists_marked_transformed_polynomial {τ L : ℂ}
    (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (hL : L ≠ 0)
    (a : Fin 9 → ℂ) (ha : ∀ i, a i ≠ 0)
    (hdisjoint : Pairwise (fun i j => ∀ k : ℤ, a i ≠ a j * τ ^ k))
    (d : ℤ) (m : ℕ) (F : Polynomial (ℂ → ℂ))
    (hbound : ∀ j : ℕ, (d / 3).toNat < j → F.coeff j = 0)
    (hsource : ∀ j : ℕ, F.coeff j ∈ Nagata.W08.automorphicSections τ
      (3 * (d - 3 * (j : ℤ))) (L ^ (d - 3 * (j : ℤ))))
    (hmarked : ∀ j : ℕ, j ≤ (d / 3).toNat → j ≤ m → ∀ i : Fin 9,
      ((m - j : ℕ) : ℕ∞) ≤ analyticOrderAt (F.coeff j) (a i)) :
    ∃ G : polynomialSections τ L (∏ i, -a i) d (m : ℤ)
        (nineThetaSection hτ hτ0 a ha).val,
      (∀ j : ℕ, ∀ z ≠ 0, (nineThetaSection hτ hτ0 a ha).val z ^ m *
        G.val.coeff j z = (nineThetaSection hτ hτ0 a ha).val z ^ j * F.coeff j z) ∧
      (F ≠ 0 → G ≠ 0) := by
  have hQ : (∏ i, -a i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => neg_ne_zero.mpr (ha i))
  refine exists_transformed_polynomial hτ0 hL hQ d m
    (nineThetaSection hτ hτ0 a ha) ?_ F hbound hsource ?_
  · intro z hz hzero
    exact Nagata.W08.markedThetaSection_zero_has_nonzero_deriv hτ hτ0 a ha hdisjoint hz hzero
  · intro j hj hjm z hz hzero
    obtain ⟨i, k, rfl⟩ := (Nagata.W08.markedThetaSection_zero_iff hτ hτ0 a ha hz).mp hzero
    rw [automorphic_order_orbit hτ0 (zpow_ne_zero _ hL)
      (⟨F.coeff j, hsource j⟩ : Nagata.W08.automorphicSections τ
        (3 * (d - 3 * (j : ℤ))) (L ^ (d - 3 * (j : ℤ)))) (ha i) k]
    exact hmarked j hj hjm i

end Nagata.CoefficientSpaces

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_HomogeneousFamilies
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Polynomial families, homogeneous lifts, and parameter transposition; Factored homogeneous families in affine charts
-/

section

/-!
# Homogeneous lifts in normal specialization

A degree-d family is a genuine polynomial in the parameter whose coefficients
are homogeneous plane polynomials of degree d. Quotients by powers of a
homogeneous equation retain exactly the required homogeneous degree.
No global section or multiplicity conclusion is stored in these definitions.
-/

namespace Nagata.Workers.W17

variable {K σ : Type*} [CommRing K] [IsDomain K]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Dividing a nonzero homogeneous polynomial by a homogeneous factor
produces a homogeneous quotient of the degree difference. -/
theorem homogeneous_factor_degree {P Q : MvPolynomial σ K} {k d : Nat}
    (hP : P.IsHomogeneous k) (hPQ : (P * Q).IsHomogeneous d)
    (hne : P * Q ≠ 0) :
    k ≤ d ∧ Q.IsHomogeneous (d - k) := by
  let H := MvPolynomial.homogeneousSubmodule σ K
  have hsame : (DirectSum.decompose H (P * Q) d : MvPolynomial σ K) = P * Q :=
    DirectSum.decompose_of_mem_same H hPQ
  have hkd : k ≤ d := by
    by_contra hk
    have hzero : (DirectSum.decompose H (P * Q) d : MvPolynomial σ K) = 0 :=
      DirectSum.coe_decompose_mul_of_left_mem_of_not_le H hP hk
    exact hne (hsame.symm.trans hzero)
  have hpart : (DirectSum.decompose H (P * Q) d : MvPolynomial σ K) =
      P * (DirectSum.decompose H Q (d - k) : MvPolynomial σ K) :=
    DirectSum.coe_decompose_mul_of_left_mem_of_le H hP hkd
  have hQ : Q = (DirectSum.decompose H Q (d - k) : MvPolynomial σ K) :=
    mul_left_cancel₀ (left_ne_zero_of_mul hne) (hsame.symm.trans hpart)
  refine ⟨hkd, ?_⟩
  change Q ∈ H (d - k)
  rw [hQ]
  exact (DirectSum.decompose H Q (d - k)).property

/-- The remainder lift in S=G^j*T has degree d-kj and kj≤d. -/
theorem homogeneous_power_remainder {S G T : MvPolynomial σ K} {d k j : Nat}
    (hS : S.IsHomogeneous d) (hG : G.IsHomogeneous k)
    (hne : S ≠ 0) (hfactor : S = G ^ j * T) :
    k * j ≤ d ∧ T.IsHomogeneous (d - k * j) := by
  apply homogeneous_factor_degree (hG.pow j)
  · rwa [← hfactor]
  · rwa [← hfactor]

/-- The normal exponent is bounded by floor(d/k), with k positive. -/
theorem homogeneous_power_exponent_bound {S G T : MvPolynomial σ K} {d k j : Nat}
    (hS : S.IsHomogeneous d) (hG : G.IsHomogeneous k)
    (hne : S ≠ 0) (hfactor : S = G ^ j * T) (hk : 0 < k) :
    j ≤ d / k := by
  apply (Nat.le_div_iff_mul_le hk).mpr
  simpa [Nat.mul_comm] using (homogeneous_power_remainder hS hG hne hfactor).1

end Nagata.Workers.W17

end

section

namespace Nagata.Workers.W17

/-- Positive-degree homogeneous equations are nonunits in the genuine
polynomial ring, including the zero equation. -/
theorem positive_homogeneous_not_isUnit {K σ : Type*} [CommRing K] [Nontrivial K]
    {G : MvPolynomial σ K} {k : ℕ} (hG : G.IsHomogeneous k) (hk : 0 < k) :
    ¬IsUnit G := by
  have hzero : MvPolynomial.eval (0 : σ → K) G = 0 := by
    rw [MvPolynomial.eval_zero]
    exact hG.coeff_eq_zero (by simpa using Nat.ne_of_lt hk)
  intro hu
  have hi := hu.map (MvPolynomial.eval (0 : σ → K))
  rw [hzero] at hi
  exact not_isUnit_zero hi

end Nagata.Workers.W17

end

section

/-!
# Lowest normal polynomial of a genuine finite polynomial family

The family is an element of A[s], not an abstract object carrying its own
conclusion. Maximal powers of G are extracted using well-founded divisibility.
The resulting polynomial lies in (A/(G))[w].
-/

namespace Nagata.Workers.W17

open scoped BigOperators

variable {A : Type*} [CommRing A] [WfDvdMonoid A]

/-- Extract maximal G-powers from all nonzero coefficients of an actual
polynomial. Values at zero coefficients are normalized to exponent zero. -/
theorem exists_factored_coefficients (S : Polynomial A) (G : A)
    (hG : ¬IsUnit G) :
    ∃ (j : Nat → Nat) (T : Nat → A),
      (∀ α, S.coeff α = G ^ j α * T α) ∧
      (∀ α, S.coeff α ≠ 0 → ¬G ∣ T α) := by
  classical
  have hfactor : ∀ α : Nat, ∃ n : Nat, ∃ t : A,
      S.coeff α = G ^ n * t ∧ (S.coeff α ≠ 0 → ¬G ∣ t) := by
    intro α
    by_cases hα : S.coeff α = 0
    · exact ⟨0, 0, by simp [hα], fun hn => (hn hα).elim⟩
    · obtain ⟨n, t, hnot, heq⟩ := WfDvdMonoid.max_power_factor' hα hG
      exact ⟨n, t, heq, fun _ => hnot⟩
  choose j T hfac hnot using hfactor
  exact ⟨j, T, hfac, hnot⟩

/-- A nonzero family has a nonzero lowest normal polynomial after reduction
modulo G. All factorization and minimum-weight data are constructed here. -/
theorem exists_nonzero_normal_initial
    (S : Polynomial A) (G : A) (hS : S ≠ 0) (hG : ¬IsUnit G) :
    ∃ (j : Nat → Nat) (T : Nat → A) (u : Nat),
      (∀ α, S.coeff α = G ^ j α * T α) ∧
      (∀ α ∈ S.support, ¬G ∣ T α) ∧
      (∀ α ∈ S.support, u ≤ α + j α) ∧
      (S.support.filter (fun α => α + j α = u)).Nonempty ∧
      (∑ α ∈ S.support.filter (fun α => α + j α = u),
        Polynomial.monomial (j α)
          (Ideal.Quotient.mk (Ideal.span ({G} : Set A)) (T α))) ≠ 0 := by
  classical
  obtain ⟨j, T, hfactor, hnot⟩ := exists_factored_coefficients S G hG
  have hnonzero : ∀ α ∈ S.support,
      Ideal.Quotient.mk (Ideal.span ({G} : Set A)) (T α) ≠ 0 := by
    intro α hα hz
    exact hnot α (Polynomial.mem_support_iff.mp hα)
      ((Ideal.Quotient.eq_zero_iff_dvd G (T α)).mp hz)
  obtain ⟨u, hmin, hselected, hinitial⟩ :=
    Nagata.W18.exists_lowest_weight_polynomial S.support j
      (fun α => Ideal.Quotient.mk (Ideal.span ({G} : Set A)) (T α))
      (Polynomial.support_nonempty.mpr hS) hnonzero
  exact ⟨j, T, u, hfactor, fun α hα => hnot α (Polynomial.mem_support_iff.mp hα),
    hmin, hselected, hinitial⟩

omit [WfDvdMonoid A] in
/-- Normalization S(0)≠0 bounds the selected weight by the extracted
G-exponent of the zeroth coefficient. -/
theorem initial_weight_bound_from_constant (S : Polynomial A)
    (j : Nat → Nat) (u : Nat) (hzero : S.coeff 0 ≠ 0)
    (hmin : ∀ α ∈ S.support, u ≤ α + j α) : u ≤ j 0 := by
  simpa using hmin 0 (Polynomial.mem_support_iff.mpr hzero)

end Nagata.Workers.W17

end

section

/-!
# Actual polynomial lifts indexed by normal degree

The source initially labels selected coefficients by the parameter exponent α.
Here we retain all actual lifts in one polynomial F(w) over the ambient ring;
its coefficient at normal degree n is the finite sum of the selected lifts
having jα=n. Mapping coefficients to A/(G) recovers the checked nonzero normal
polynomial. This is suitable for literal line restriction and evaluation maps.
-/

namespace Nagata.Workers.W17

open scoped BigOperators
variable {A : Type*} [CommRing A]

/-- Grouping by normal exponent retains actual coefficient-ring elements. -/
theorem coeff_liftedNormalPolynomial
    (indices : Finset Nat) (j : Nat → Nat) (T : Nat → A) (n : Nat) :
    (liftedNormalPolynomial indices j T).coeff n =
      ∑ α ∈ indices.filter (fun α => j α = n), T α := by
  classical
  simp only [liftedNormalPolynomial, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial, Finset.sum_filter]

/-- Mapping the actual lifted polynomial gives the literal quotient sum. -/
theorem map_liftedNormalPolynomial {B : Type*} [CommRing B]
    (indices : Finset Nat) (j : Nat → Nat) (T : Nat → A) (f : A →+* B) :
    (liftedNormalPolynomial indices j T).map f =
      ∑ α ∈ indices, Polynomial.monomial (j α) (f (T α)) := by
  simp only [liftedNormalPolynomial, Polynomial.map_sum, Polynomial.map_monomial]

/-- A bound for selected exponents is a bound for every nonzero coefficient. -/
theorem coeff_liftedNormalPolynomial_eq_zero_above
    (indices : Finset Nat) (j : Nat → Nat) (T : Nat → A) (bound n : Nat)
    (hbound : ∀ α ∈ indices, j α ≤ bound) (hn : bound < n) :
    (liftedNormalPolynomial indices j T).coeff n = 0 := by
  classical
  have hempty : indices.filter (fun α => j α = n) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro α hα heq
    have hle : n ≤ bound := heq ▸ hbound α hα
    exact (Nat.not_lt_of_ge hle) hn
  rw [coeff_liftedNormalPolynomial, hempty, Finset.sum_empty]

end Nagata.Workers.W17

end

section

/-!
# The actual homogeneous-monomial jet-matrix family
-/

namespace Nagata.Workers.W17

open scoped BigOperators
open Nagata.W27

variable {K : Type*} [CommRing K]

theorem coeff_indexedPlaneFamily (d : Nat)
    (q : HomogeneousMonomial d → Polynomial K) (α : Nat) :
    (indexedPlaneFamily d q).coeff α =
      ∑ ν : HomogeneousMonomial d, MvPolynomial.monomial ν.val ((q ν).coeff α) := by
  classical
  unfold indexedPlaneFamily
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro ν hν
  rw [Polynomial.coeff_mul_C, Polynomial.coeff_map, MvPolynomial.C_mul_monomial, mul_one]

theorem monomial_coeff_indexedPlaneFamily (d : Nat)
    (q : HomogeneousMonomial d → Polynomial K) (α : Nat) (ν : HomogeneousMonomial d) :
    ((indexedPlaneFamily d q).coeff α).coeff ν.val = (q ν).coeff α := by
  classical
  rw [coeff_indexedPlaneFamily, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single ν]
  · simp
  · intro b hb hne
    simp only [ite_eq_right_iff]
    intro he
    exact (hne (Subtype.ext he)).elim
  · simp

theorem indexedPlaneFamily_homogeneous (d : Nat)
    (q : HomogeneousMonomial d → Polynomial K) (α : Nat) :
    ((indexedPlaneFamily d q).coeff α).IsHomogeneous d := by
  rw [coeff_indexedPlaneFamily]
  apply MvPolynomial.IsHomogeneous.sum
  intro ν hν
  exact MvPolynomial.isHomogeneous_monomial _ ν.property

theorem indexedPlaneFamily_constant_ne_zero (d : Nat)
    (q : HomogeneousMonomial d → Polynomial K)
    (hq : ∃ ν, (q ν).coeff 0 ≠ 0) :
    (indexedPlaneFamily d q).coeff 0 ≠ 0 := by
  obtain ⟨ν, hν⟩ := hq
  intro hz
  have h := monomial_coeff_indexedPlaneFamily d q 0 ν
  rw [hz, MvPolynomial.coeff_zero] at h
  exact hν h.symm

theorem eval_indexedPlaneFamily (d : Nat)
    (q : HomogeneousMonomial d → Polynomial K) (s : K) :
    (indexedPlaneFamily d q).eval (MvPolynomial.C s) =
      ∑ ν : HomogeneousMonomial d, MvPolynomial.monomial ν.val ((q ν).eval s) := by
  classical
  unfold indexedPlaneFamily
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro ν hν
  rw [Polynomial.eval_mul, Polynomial.eval_map_apply, Polynomial.eval_C,
    MvPolynomial.C_mul_monomial, mul_one]

/-- The specialization is the exact form used by the finite jet matrix. -/
theorem eval_indexedPlaneFamily_eq_coordinates_symm (d : Nat)
    (q : HomogeneousMonomial d → Polynomial K) (s : K) :
    (indexedPlaneFamily d q).eval (MvPolynomial.C s) =
      ((homogeneousCoordinates d).symm (fun ν => (q ν).eval s)).val := by
  classical
  rw [eval_indexedPlaneFamily]
  let F : MvPolynomial.homogeneousSubmodule (Fin 3) K d :=
    ⟨∑ ν : HomogeneousMonomial d, MvPolynomial.monomial ν.val ((q ν).eval s),
      MvPolynomial.IsHomogeneous.sum _ _ _
        (fun ν _ => MvPolynomial.isHomogeneous_monomial _ ν.property)⟩
  have hcoord : homogeneousCoordinates d F = fun ν => (q ν).eval s := by
    funext ν
    change F.val.coeff ν.val = (q ν).eval s
    dsimp only [F]
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single ν]
    · simp
    · intro b hb hne
      simp only [ite_eq_right_iff]
      intro he
      exact (hne (Subtype.ext he)).elim
    · simp
  have hF : F = (homogeneousCoordinates d).symm (fun ν => (q ν).eval s) := by
    apply (homogeneousCoordinates d).injective
    rw [LinearEquiv.apply_symm_apply]
    exact hcoord
  exact congrArg Subtype.val hF

end Nagata.Workers.W17

end

section

/-!
# Degree-bounded initial polynomial of an actual plane-form family

This assembles maximal equation-divisibility, homogeneous quotient degrees,
and noncancellation. The output retains actual plane-polynomial lifts Tα,
not merely abstract sections. The geometric normal-bundle and order limits
are not asserted by this algebraic theorem.
-/

namespace Nagata.Workers.W17

open scoped BigOperators

variable {K : Type*} [Field K]

/-- All algebraic initial-form data, including actual homogeneous lifts and
floor(d/k) bounds, are constructed from a genuine polynomial family. -/
theorem exists_degree_bounded_plane_initial
    (S : Polynomial (MvPolynomial (Fin 3) K))
    (G : MvPolynomial (Fin 3) K) (d k : Nat)
    (hcoeff : ∀ α, (S.coeff α).IsHomogeneous d)
    (hG : G.IsHomogeneous k) (hunit : ¬IsUnit G) (hk : 0 < k)
    (hzero : S.coeff 0 ≠ 0) :
    ∃ (j : Nat → Nat) (T : Nat → MvPolynomial (Fin 3) K) (u : Nat),
      (∀ α, S.coeff α = G ^ j α * T α) ∧
      (∀ α ∈ S.support, ¬G ∣ T α) ∧
      (∀ α ∈ S.support, j α ≤ d / k ∧ (T α).IsHomogeneous (d - k * j α)) ∧
      (∀ α ∈ S.support, u ≤ α + j α) ∧
      u ≤ d / k ∧
      (S.support.filter (fun α => α + j α = u)).Nonempty ∧
      (∑ α ∈ S.support.filter (fun α => α + j α = u),
        Polynomial.monomial (j α)
          (Ideal.Quotient.mk
            (Ideal.span ({G} : Set (MvPolynomial (Fin 3) K))) (T α))) ≠ 0 := by
  classical
  have hS : S ≠ 0 := by
    intro hS
    apply hzero
    rw [hS, Polynomial.coeff_zero]
  obtain ⟨j, T, u, hfactor, hnot, hmin, hselected, hinitial⟩ :=
    exists_nonzero_normal_initial S G hS hunit
  have hdegree : ∀ α ∈ S.support,
      j α ≤ d / k ∧ (T α).IsHomogeneous (d - k * j α) := by
    intro α hα
    have hn : S.coeff α ≠ 0 := Polynomial.mem_support_iff.mp hα
    exact ⟨homogeneous_power_exponent_bound (hcoeff α) hG hn (hfactor α) hk,
      (homogeneous_power_remainder (hcoeff α) hG hn (hfactor α)).2⟩
  have hu : u ≤ d / k :=
    (initial_weight_bound_from_constant S j u hzero hmin).trans
      (hdegree 0 (Polynomial.mem_support_iff.mpr hzero)).1
  exact ⟨j, T, u, hfactor, hnot, hdegree, hmin, hu, hselected, hinitial⟩

end Nagata.Workers.W17

end

section

/-! Grouping the selected actual homogeneous lifts by normal degree preserves
exact coefficient degrees, including zero coefficients and unequal labels. -/

namespace Nagata.Workers.W17

variable {K σ : Type*} [CommRing K]

/-- Actual grouped plane coefficients have exactly the manuscript's degree. -/
theorem homogeneous_coeff_liftedNormalPolynomial
    (indices : Finset Nat) (j : Nat → Nat) (T : Nat → MvPolynomial σ K)
    (d k : Nat) (hT : ∀ α ∈ indices, (T α).IsHomogeneous (d - k * j α))
    (n : Nat) :
    ((liftedNormalPolynomial indices j T).coeff n).IsHomogeneous (d - k * n) := by
  rw [coeff_liftedNormalPolynomial]
  apply MvPolynomial.IsHomogeneous.sum
  intro α hα
  have hmem := (Finset.mem_filter.mp hα).1
  have heq := (Finset.mem_filter.mp hα).2
  simpa only [heq] using hT α hmem

/-- Every nonzero coefficient has an exponent within the selected degree bound. -/
theorem nonzero_coeff_liftedNormalPolynomial_bound
    (indices : Finset Nat) (j : Nat → Nat) (T : Nat → MvPolynomial σ K)
    (bound n : Nat) (hbound : ∀ α ∈ indices, j α ≤ bound)
    (hne : (liftedNormalPolynomial indices j T).coeff n ≠ 0) : n ≤ bound := by
  apply Nat.le_of_not_gt
  intro hn
  exact hne (coeff_liftedNormalPolynomial_eq_zero_above indices j T bound n hbound hn)

end Nagata.Workers.W17

end

section

/-! Exact polynomial reconstruction in each genuine affine projective chart. -/
namespace Nagata.Workers.W17
open scoped BigOperators

/-- Dehomogenizing a factored homogeneous family yields exactly the finite
G-adic polynomial family consumed by analytic normal specialization. -/
theorem directChart_factored_family
    (S : Polynomial (MvPolynomial (Fin 3) ℂ))
    (G : MvPolynomial (Fin 3) ℂ) (j : ℕ → ℕ)
    (T : ℕ → MvPolynomial (Fin 3) ℂ)
    (hfactor : ∀ α, S.coeff α = G ^ j α * T α)
    (c : Fin 3) (s : ℂ) :
    Nagata.W27.directChartHom c (S.eval (MvPolynomial.C s)) =
      Nagata.Workers.W28.factoredPlaneFamily S.support j
        (fun α => Nagata.W27.directChartHom c (T α))
        (Nagata.W27.directChartHom c G) s := by
  classical
  rw [Polynomial.eval_eq_sum]
  unfold Polynomial.sum Nagata.Workers.W28.factoredPlaneFamily
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro α hα
  rw [hfactor, map_mul, map_mul, map_pow, map_pow]
  simp only [Nagata.W27.directChartHom, MvPolynomial.eval₂Hom_C, map_pow]
  ring

end Nagata.Workers.W17

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_UniversalReduction
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Permutation, universal support, and simultaneous multiplicity reduction
-/

section

/-!
# The permutation-product reduction for actual homogeneous equations
-/

noncomputable section
namespace Nagata.W13
open ProjectiveGeometry
open scoped BigOperators

/-- Raising each actual equation to a power scales its degree and every
multiplicity lower bound, so universal systems are closed under common multiples. -/
theorem universalSupport_pow {r d : ℕ} {m : Fin r → ℕ}
    (h : UniversalSupport r d m) (N : ℕ) :
    UniversalSupport r (d * N) (fun i => m i * N) := by
  intro p
  obtain ⟨F, hne, hhom, hm⟩ := h p
  exact ⟨F ^ N, pow_ne_zero N hne, hhom.pow N,
    fun i => multiplicityAtLeast_pow (hm i) N⟩

end Nagata.W13

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_UniversalFamilies
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Universal polynomial families and moving matrix kernels
-/

section

/-!
# Polynomial-coordinate substitution in the actual jet coefficient matrix
-/
noncomputable section
namespace Nagata.Workers.W14

/-- Evaluating after polynomial-coordinate substitution equals evaluating each
coordinate first; the identity is of actual matrices. -/
theorem specialize_parameterMatrix {K σ ρ κ : Type*} [CommRing K]
    (A : Matrix ρ κ (MvPolynomial σ K)) (p : σ → Polynomial K) (s : K) :
    (parameterMatrix A p).map (Polynomial.evalRingHom s) =
      A.map (MvPolynomial.eval (fun j => (p j).eval s)) := by
  have hc : (Polynomial.evalRingHom s).comp (Polynomial.C : K →+* Polynomial K) =
      RingHom.id K := by
    ext x
    simp
  funext row col
  change (Polynomial.evalRingHom s)
      (MvPolynomial.eval₂Hom Polynomial.C p (A row col)) = _
  rw [MvPolynomial.map_eval₂Hom, hc]
  rfl

theorem parameterMatrix_mulVec {K σ ρ κ : Type*} [CommRing K] [Fintype κ]
    (A : Matrix ρ κ (MvPolynomial σ K)) (p : σ → Polynomial K)
    (s : K) (v : κ → K) :
    ((parameterMatrix A p).map (Polynomial.evalRingHom s)).mulVec v =
      Nagata.W27.coefficientLinearMap A (fun j => (p j).eval s) v := by
  rw [specialize_parameterMatrix]
  rfl

/-- Nonzero solutions of the specialized actual jet equations supply a
normalized polynomial coefficient family in their parameter-substituted matrix. -/
theorem normalized_kernel_of_parameter_equations
    {K σ ρ κ : Type*} [Field K] [Infinite K]
    [Fintype κ] [Fintype ρ] [DecidableEq κ] [DecidableEq ρ]
    (A : Matrix ρ κ (MvPolynomial σ K)) (p : σ → Polynomial K) (E : Finset K)
    (hkernel : ∀ s ∉ E, ∃ v : κ → K, v ≠ 0 ∧
      Nagata.W27.coefficientLinearMap A (fun j => (p j).eval s) v = 0) :
    ∃ q : κ → Polynomial K, (∃ i, (q i).coeff 0 ≠ 0) ∧
      (parameterMatrix A p).mulVec q = 0 := by
  apply Nagata.W18.normalized_kernel_of_general_specialized_kernel (parameterMatrix A p) E
  intro s hs
  obtain ⟨v, hv, heq⟩ := hkernel s hs
  exact ⟨v, hv, by rw [parameterMatrix_mulVec]; exact heq⟩

end Nagata.Workers.W14

end
end

section

/-!
# Genuine universal equations along polynomial affine-chart motions
-/
noncomputable section
namespace Nagata.Workers.W14
open Nagata.ProjectiveGeometry

/-- Actual universal homogeneous equations give actual nonzero specialized
kernels along every good polynomial affine-chart motion. -/
theorem universalSupport_general_chart_kernels {r d : ℕ} {m : Fin r → ℕ}
    (hU : Nagata.W13.UniversalSupport r d m)
    (c : Fin r → Fin 3) (p : Fin r × Fin 2 → Polynomial ℂ)
    (hbase : Function.Injective
      (configurationChartEmbedding c (fun ij => (p ij).eval 0))) :
    ∃ E : Finset ℂ, 0 ∉ E ∧ ∀ s ∉ E,
      ∃ v : Nagata.W27.HomogeneousMonomial d → ℂ, v ≠ 0 ∧
        Nagata.W27.coefficientLinearMap (Nagata.W27.chartPlaneJetMatrix c d m)
          (fun ij => (p ij).eval s) v = 0 := by
  obtain ⟨E, hE0, hE⟩ := chart_polynomial_motion_cofinite c p hbase
  refine ⟨E, hE0, ?_⟩
  intro s hs
  obtain ⟨F, hF, hhom, hmult⟩ := hU
    ⟨configurationChartEmbedding c (fun ij => (p ij).eval s), hE s hs⟩
  apply (Nagata.W27.exists_nonzero_form_iff_chart_kernel c d m
    (fun ij => (p ij).eval s)).1
  refine ⟨⟨F, hhom⟩, hF, ?_⟩
  intro i
  exact order_directChart_of_multiplicity (c i) (fun j => (p (i, j)).eval s) (m i) (hmult i)

/-- Complete algebraic family bridge along genuine moving projective tuples:
from an actual universal system to a polynomial coefficient family with a
nonzero constant coefficient, in the genuine global homogeneous jet matrix. -/
theorem universalSupport_normalized_parameter_family {r d : ℕ} {m : Fin r → ℕ}
    (hU : Nagata.W13.UniversalSupport r d m)
    (c : Fin r → Fin 3) (p : Fin r × Fin 2 → Polynomial ℂ)
    (hbase : Function.Injective
      (configurationChartEmbedding c (fun ij => (p ij).eval 0))) :
    ∃ q : Nagata.W27.HomogeneousMonomial d → Polynomial ℂ,
      (∃ i, (q i).coeff 0 ≠ 0) ∧
      (parameterMatrix (Nagata.W27.chartPlaneJetMatrix c d m) p).mulVec q = 0 := by
  classical
  obtain ⟨E, _, hE⟩ := universalSupport_general_chart_kernels hU c p hbase
  exact normalized_kernel_of_parameter_equations
    (Nagata.W27.chartPlaneJetMatrix c d m) p E hE

end Nagata.Workers.W14

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_CoverNormal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Universal normal polynomials on line and smooth curve coverings
-/

section

/-! Genuine universal support produces one normalized homogeneous polynomial
family whose actual chart multiplicities hold at every parameter. -/

namespace Nagata.Workers.W17
open Nagata.W27 Nagata.Workers.W14 Nagata.ProjectiveGeometry

/-- A polynomial kernel family specializes to actual chart ideal powers. -/
theorem indexedPlaneFamily_chart_orders {r d : ℕ} (m : Fin r → ℕ)
    (c : Fin r → Fin 3) (p : Fin r × Fin 2 → Polynomial ℂ)
    (q : HomogeneousMonomial d → Polynomial ℂ)
    (hq : (parameterMatrix (chartPlaneJetMatrix c d m) p).mulVec q = 0)
    (s : ℂ) :
    ∀ i, Nagata.AffineMultiplicity.orderAtLeast (fun j => (p (i,j)).eval s) (m i)
      (directChartHom (c i) ((indexedPlaneFamily d q).eval (MvPolynomial.C s))) := by
  have hspec := Nagata.W18.specialize_polynomial_kernel
    (parameterMatrix (chartPlaneJetMatrix c d m) p) q hq s
  rw [parameterMatrix_mulVec] at hspec
  let F := (homogeneousCoordinates (R := ℂ) d).symm (fun ν => (q ν).eval s)
  have hcoord : homogeneousCoordinates d F = fun ν => (q ν).eval s :=
    (homogeneousCoordinates d).apply_symm_apply _
  have horders := (chart_orders_iff_kernel c d m (fun ij => (p ij).eval s) F).mpr
    (by rw [hcoord]; exact hspec)
  simpa only [eval_indexedPlaneFamily_eq_coordinates_symm, F] using horders

/-- The actual family is nonzero at parameter zero and homogeneous of degree d;
all moving-configuration ordinary orders hold without a genericity assumption
on the parameter after the polynomial kernel identity is established. -/
theorem universalSupport_polynomial_family {r d : ℕ} {m : Fin r → ℕ}
    (hU : Nagata.W13.UniversalSupport r d m)
    (c : Fin r → Fin 3) (p : Fin r × Fin 2 → Polynomial ℂ)
    (hbase : Function.Injective
      (configurationChartEmbedding c (fun ij => (p ij).eval 0))) :
    ∃ S : Polynomial (MvPolynomial (Fin 3) ℂ),
      S.coeff 0 ≠ 0 ∧ (∀ α, (S.coeff α).IsHomogeneous d) ∧
      ∀ s i, Nagata.AffineMultiplicity.orderAtLeast (fun j => (p (i,j)).eval s) (m i)
        (directChartHom (c i) (S.eval (MvPolynomial.C s))) := by
  obtain ⟨q, hzero, hq⟩ := universalSupport_normalized_parameter_family hU c p hbase
  exact ⟨indexedPlaneFamily d q, indexedPlaneFamily_constant_ne_zero d q hzero,
    indexedPlaneFamily_homogeneous d q, indexedPlaneFamily_chart_orders m c p q hq⟩

end Nagata.Workers.W17

end

section

namespace Nagata.Workers.W17
open scoped BigOperators
open Nagata.ProjectiveGeometry

/-- The complete algebraic input to normal specialization comes from actual
universal homogeneous equations along any distinct-based polynomial motion. -/
theorem universalSupport_degree_bounded_normal_data {r d : ℕ} {m : Fin r → ℕ}
    (hU : Nagata.W13.UniversalSupport r d m)
    (c : Fin r → Fin 3) (p : Fin r × Fin 2 → Polynomial ℂ)
    (hbase : Function.Injective
      (configurationChartEmbedding c (fun ij => (p ij).eval 0)))
    (G : MvPolynomial (Fin 3) ℂ) (k : ℕ)
    (hG : G.IsHomogeneous k) (hunit : ¬IsUnit G) (hk : 0 < k) :
    ∃ (I : Finset ℕ) (j : ℕ → ℕ) (T : ℕ → MvPolynomial (Fin 3) ℂ) (u : ℕ),
      (∀ α ∈ I, ¬G ∣ T α) ∧
      (∀ α ∈ I, j α ≤ d / k ∧ (T α).IsHomogeneous (d - k * j α)) ∧
      (∀ α ∈ I, u ≤ α + j α) ∧ u ≤ d / k ∧
      (I.filter (fun α => α + j α = u)).Nonempty ∧
      ((liftedNormalPolynomial (I.filter (fun α => α + j α = u)) j T).map
        (Ideal.Quotient.mk (Ideal.span ({G} : Set (MvPolynomial (Fin 3) ℂ))))) ≠ 0 ∧
      ∀ s i, Nagata.AffineMultiplicity.orderAtLeast (fun z => (p (i,z)).eval s) (m i)
        (Nagata.Workers.W28.factoredPlaneFamily I j
          (fun α => Nagata.W27.directChartHom (c i) (T α))
          (Nagata.W27.directChartHom (c i) G) s) := by
  classical
  obtain ⟨S, hzero, hcoeff, horders⟩ := universalSupport_polynomial_family hU c p hbase
  obtain ⟨j, T, u, hfactor, hnot, hdeg, hmin, hu, hsel, hinit⟩ :=
    exists_degree_bounded_plane_initial S G d k hcoeff hG hunit hk hzero
  refine ⟨S.support, j, T, u, hnot, hdeg, hmin, hu, hsel, ?_, ?_⟩
  · simpa only [map_liftedNormalPolynomial] using hinit
  · intro s i
    rw [← directChart_factored_family S G j T hfactor (c i) s]
    exact horders s i

end Nagata.Workers.W17

end

section

/-! Literal polynomial motions with prescribed homogeneous normal displacement.
The vectors are constructed from the actual partial derivative, never supplied
by a normal-bundle existence field. -/
noncomputable section
namespace Nagata.Workers.W17
open Nagata.Workers.W28 Nagata.ProjectiveGeometry

/-- The parameter-zero tuple of these motions is exactly the given genuine
projective tuple in its selected affine charts. -/
theorem coveringMotion_base_injective {r : ℕ}
    (c : Fin r → Fin 3) (p V : Fin r → ComplexPlane)
    (hbase : Function.Injective (fun b => chartPoint₂ (c b) (planeCoordinate (p b)))) :
    Function.Injective (configurationChartEmbedding c
      (fun ba => (affineCoordinateMotion (p ba.1) (V ba.1) ba.2).eval 0)) := by
  change Function.Injective (fun index => chartPoint₂ (c index)
    (fun coordinate => (affineCoordinateMotion (p index) (V index) coordinate).eval 0))
  simpa only [affineCoordinateMotion_eval, zero_smul, add_zero] using hbase

end Nagata.Workers.W17

end
end

section

/-! Simultaneous homogeneous normal specialization on an actual analytic
parametrized plane curve. All polynomial families, velocities, coefficient
factorizations, selected weights and local normal orders are constructed.
The geometric hypotheses describe only the genuine coordinate functions and
chosen smooth marked projective points. -/
noncomputable section
namespace Nagata.Workers.W17
open scoped Topology BigOperators
open Nagata.Workers.W28 Nagata.ProjectiveGeometry

theorem universalSupport_smooth_covering_normal_polynomial {r d : ℕ} {m : Fin r → ℕ}
    (hU : Nagata.W13.UniversalSupport r d m)
    (G : MvPolynomial (Fin 3) ℂ) (k : ℕ)
    (hG : G.IsHomogeneous k) (hk : 0 < k)
    (X : Fin 3 → ℂ → ℂ) (chart : Fin r → Fin 3) (z w : Fin r → ℂ)
    (hz : ∀ b, z b ≠ 0) (hc : ∀ b, X (chart b) (z b) ≠ 0)
    (hX : ∀ b a, AnalyticAt ℂ (X a) (z b))
    (hzero : ∀ t : ℂ, t ≠ 0 → MvPolynomial.eval (fun a => X a t) G = 0)
    (hbase : Function.Injective (fun b => chartPoint₂ (chart b)
      (planeCoordinate (normalizedCurvePoint X (chart b) (z b)))))
    (hdifferential : ∀ b, polynomialGradient (Nagata.W27.directChartHom (chart b) G)
      (normalizedCurvePoint X (chart b) (z b)) ≠ 0) :
    ∃ F : Polynomial (MvPolynomial (Fin 3) ℂ),
      (∀ n, (F.coeff n).IsHomogeneous (d-k*n)) ∧
      (∀ n, F.coeff n ≠ 0 → k*n ≤ d) ∧
      F.map (Ideal.Quotient.mk (Ideal.span ({G} : Set (MvPolynomial (Fin 3) ℂ)))) ≠ 0 ∧
      ∀ b, HasAnalyticOrderAtLeast (𝕜 := ℂ)
        (Nagata.CoefficientSpaces.ambientNormalScalar X F)
        (z b,w b) (m b) := by
  classical
  let point : Fin r → ComplexPlane := fun b => normalizedCurvePoint X (chart b) (z b)
  have hvelocity : ∀ b, ∃ V : ComplexPlane,
      polynomialGradient (Nagata.W27.directChartHom (chart b) G) (point b) V =
        w b / X (chart b) (z b) ^ k := by
    intro b
    exact Nagata.W29.affinePolynomialGradient_surjective _ _
      ((polynomialGradient_ne_zero_iff_partials _ _).mp (hdifferential b)) _
  choose V hV using hvelocity
  let motion : Fin r × Fin 2 → Polynomial ℂ := fun ba =>
    affineCoordinateMotion (point ba.1) (V ba.1) ba.2
  have hb := coveringMotion_base_injective chart point V hbase
  obtain ⟨I,j,T,u,hnot,hdeg,hmin,hu,hsel,hne,horders⟩ :=
    universalSupport_degree_bounded_normal_data hU chart motion hb G k hG
      (positive_homogeneous_not_isUnit hG hk) hk
  let selected := I.filter (fun α => α+j α=u)
  let F := liftedNormalPolynomial selected j T
  have hhom : ∀ α ∈ selected, (T α).IsHomogeneous (d-k*j α) :=
    fun α hα => (hdeg α (Finset.mem_filter.mp hα).1).2
  have hbound : ∀ α ∈ selected, j α ≤ d/k :=
    fun α hα => (hdeg α (Finset.mem_filter.mp hα).1).1
  refine ⟨F, homogeneous_coeff_liftedNormalPolynomial selected j T d k hhom, ?_, hne, ?_⟩
  · intro n hn
    have hb := nonzero_coeff_liftedNormalPolynomial_bound selected j T (d/k) n hbound hn
    have hh := (Nat.le_div_iff_mul_le hk).mp hb
    simpa only [Nat.mul_comm] using hh
  · intro b
    have hcurve : ∀ᶠ t in 𝓝 (z b), MvPolynomial.eval (fun a => X a t) G = 0 :=
      (eventually_ne_nhds (hz b)).mono fun t ht => hzero t ht
    have ho : ∀ᶠ s : ℂ in 𝓝 0, s ∉ (∅ : Finset ℂ) →
        Nagata.AffineMultiplicity.orderAtLeast (planeCoordinate (point b+s • V b)) (m b)
          (factoredPlaneFamily I j (fun α => Nagata.W27.directChartHom (chart b) (T α))
            (Nagata.W27.directChartHom (chart b) G) s) := by
      exact Filter.Eventually.of_forall fun s _ => by
        simpa only [motion, affineCoordinateMotion_eval] using horders s b
    have h := homogeneous_normal_specialization_of_nonzero_differential I j T u hmin d k
      (fun α hα => (hdeg α hα).2)
      (fun α hα => by
        have hh := (Nat.le_div_iff_mul_le hk).mp (hdeg α hα).1
        simpa only [Nat.mul_comm] using hh)
      G hG X (chart b) (z b) (w b) (hX b) (hc b) hcurve (hdifferential b) (V b) (hV b)
      ∅ (m b) ho
    apply h.congr
    exact Filter.Eventually.of_forall fun q => by
      simp [Nagata.CoefficientSpaces.ambientNormalScalar, F, liftedNormalPolynomial, selected,
        Polynomial.map_sum, Polynomial.eval_finsetSum, mul_comm]

end Nagata.Workers.W17

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_HomogeneousIdeals
attribute [-simp] _root_.OAI.Nagata.W06.TorusConfiguration.sourceCoordinateSections_val _root_.OAI.Nagata.Workers.W10.highCoefficientMap_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Homogeneous relation components and principal cubic ideals
-/

section

/-! A polynomial vanishing on infinitely many scalar multiples of a fixed vector
has every homogeneous component vanishing there. This is finite polynomial algebra;
its application to automorphic section orbits is proved separately. -/
noncomputable section
namespace Nagata.Workers.W25
open scoped BigOperators

theorem eval_scalarLinePolynomial {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℂ) (x : σ → ℂ) (t : ℂ) :
    (scalarLinePolynomial P x).eval t = MvPolynomial.eval (fun i => t * x i) P := by
  classical
  unfold scalarLinePolynomial
  rw [Polynomial.eval_finsetSum]
  conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent P]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Polynomial.eval_monomial,
    Nagata.W16.homogeneous_eval_scale (MvPolynomial.homogeneousComponent_isHomogeneous n P)]
  exact mul_comm _ _

theorem coeff_scalarLinePolynomial {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℂ) (x : σ → ℂ) (n : ℕ) :
    (scalarLinePolynomial P x).coeff n =
      MvPolynomial.eval x (MvPolynomial.homogeneousComponent n P) := by
  classical
  by_cases hn : n < P.totalDegree + 1
  · simp [scalarLinePolynomial, Polynomial.coeff_monomial, hn]
  · have hdeg : P.totalDegree < n := by omega
    simp [scalarLinePolynomial, Polynomial.coeff_monomial, hn,
      MvPolynomial.homogeneousComponent_eq_zero n P hdeg]

theorem homogeneousComponent_eval_zero_of_infinite_scalars {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℂ) (x : σ → ℂ) (S : Set ℂ) (hS : S.Infinite)
    (hP : ∀ t ∈ S, MvPolynomial.eval (fun i => t * x i) P = 0) (n : ℕ) :
    MvPolynomial.eval x (MvPolynomial.homogeneousComponent n P) = 0 := by
  have hzero : scalarLinePolynomial P x = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot _ (hS.mono (fun t ht => by
      change (scalarLinePolynomial P x).eval t = 0
      rw [eval_scalarLinePolynomial]
      exact hP t ht))
  rw [← coeff_scalarLinePolynomial, hzero, Polynomial.coeff_zero]

end Nagata.Workers.W25

end
end

section

/-! Common automorphy produces infinitely many scalar multiples at each nonzero
cover point. The argument uses finite sets, not an assumed density theorem. -/
noncomputable section
namespace Nagata.Workers.W25

/-- An everywhere nonzero recurrence with injective successive multipliers
cannot take only finitely many values. -/
theorem infinite_range_of_injective_multipliers (a b : ℕ → ℂ)
    (ha : ∀ n, a n ≠ 0) (hb : Function.Injective b)
    (hab : ∀ n, a (n + 1) = b n * a n) : (Set.range a).Infinite := by
  intro hfinite
  have hinj : Function.Injective (fun n => (a n, a (n + 1))) := by
    intro n m h
    have h0 : a n = a m := congrArg Prod.fst h
    have h1 : a (n + 1) = a (m + 1) := congrArg Prod.snd h
    apply hb
    apply mul_right_cancel₀ (ha n)
    rw [← hab n, h0, ← hab m]
    exact h1
  have hpair : (Set.range (fun n => (a n, a (n + 1)))).Finite :=
    (hfinite.prod hfinite).subset (by rintro _ ⟨n, rfl⟩; exact ⟨⟨n, rfl⟩, ⟨n+1, rfl⟩⟩)
  exact (Set.infinite_range_of_injective hinj) hpair

theorem cubicOrbitScale_ne_zero {τ γ z : ℂ}
    (hτ : τ ≠ 0) (hγ : γ ≠ 0) (hz : z ≠ 0) (n : ℕ) :
    cubicOrbitScale τ γ z n ≠ 0 := by
  induction n with
  | zero => exact one_ne_zero
  | succ n ih => exact mul_ne_zero (mul_ne_zero hγ (zpow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hτ) hz))) ih

theorem cubic_section_eval_period_iterate {τ γ z : ℂ}
    (hτ : τ ≠ 0) (hz : z ≠ 0) (s : Nagata.W08.automorphicSections τ 3 γ) (n : ℕ) :
    s.val (τ ^ n * z) = cubicOrbitScale τ γ z n * s.val z := by
  induction n with
  | zero => simp [cubicOrbitScale]
  | succ n ih =>
    rw [pow_succ, mul_comm (τ ^ n) τ, mul_assoc,
      s.property.2.2 _ (mul_ne_zero (pow_ne_zero _ hτ) hz), ih]
    simp only [cubicOrbitScale, mul_assoc]

/-- Distinct period powers give distinct cubic automorphy multipliers. -/
theorem cubic_period_multiplier_injective {τ γ z : ℂ}
    (hτ : τ ≠ 0) (hτnorm : ‖τ‖ < 1) (hγ : γ ≠ 0) (hz : z ≠ 0) :
    Function.Injective (fun n : ℕ => γ * (τ ^ n * z) ^ (-3 : ℤ)) := by
  intro n m h
  have hnorm := congrArg norm h
  simp only [norm_mul, norm_zpow, norm_pow] at hnorm
  have hp := mul_left_cancel₀ (norm_ne_zero_iff.mpr hγ) hnorm
  have hb := (zpow_left_inj₀
    (mul_nonneg (pow_nonneg (norm_nonneg τ) n) (norm_nonneg z))
    (mul_nonneg (pow_nonneg (norm_nonneg τ) m) (norm_nonneg z))
    (by decide : (-3 : ℤ) ≠ 0)).mp hp
  have he := mul_right_cancel₀ (norm_ne_zero_iff.mpr hz) hb
  exact (pow_right_injective₀ (norm_pos_iff.mpr hτ) (ne_of_lt hτnorm)) he

/-- At every nonzero point, the common cubic period scalars have infinite range. -/
theorem cubicOrbitScale_infinite {τ γ z : ℂ}
    (hτ : τ ≠ 0) (hτnorm : ‖τ‖ < 1) (hγ : γ ≠ 0) (hz : z ≠ 0) :
    (Set.range (cubicOrbitScale τ γ z)).Infinite :=
  infinite_range_of_injective_multipliers _ _
    (cubicOrbitScale_ne_zero hτ hγ hz)
    (cubic_period_multiplier_injective hτ hτnorm hγ hz) (fun _ => rfl)

end Nagata.Workers.W25

end
end

section

/-! Homogeneous-component closure of the actual relation ideal follows from
common automorphy, not from an assumption on the algebraic image. -/
namespace Nagata.Workers.W25

/-- Every homogeneous component of an actual section relation is again a relation.
The common degree-three automorphy supplies infinitely many scalar zeros at each
nonzero cover point. No injectivity or base-point-free hypothesis is needed. -/
theorem homogeneousComponent_mem_cubicSectionRelationIdeal {τ γ : ℂ}
    (hτ : τ ≠ 0) (hτnorm : ‖τ‖ < 1) (hγ : γ ≠ 0)
    (b : Fin 3 → Nagata.W08.automorphicSections τ 3 γ)
    (P : MvPolynomial (Fin 3) ℂ)
    (hP : P ∈ polynomialRelationIdeal (fun i => (b i).val)) (n : ℕ) :
    MvPolynomial.homogeneousComponent n P ∈
      polynomialRelationIdeal (fun i => (b i).val) := by
  apply (mem_polynomialRelationIdeal _ _).mpr
  intro z hz
  apply homogeneousComponent_eval_zero_of_infinite_scalars P (fun i => (b i).val z)
    (Set.range (cubicOrbitScale τ γ z)) (cubicOrbitScale_infinite hτ hτnorm hγ hz)
  rintro t ⟨k, rfl⟩
  have heval := (mem_polynomialRelationIdeal _ P).mp hP
    (τ ^ k * z) (mul_ne_zero (pow_ne_zero _ hτ) hz)
  have hfun : (fun i => cubicOrbitScale τ γ z k * (b i).val z) =
      (fun i => (b i).val (τ ^ k * z)) :=
    funext (fun i => (cubic_section_eval_period_iterate hτ hz (b i) k).symm)
  rw [hfun]
  exact heval

end Nagata.Workers.W25

end

section

/-! The actual section relation ideal is homogeneous in mathlib's ordinary
polynomial grading; its component-closure proof is supplied by period orbits. -/
namespace Nagata.Workers.W25
attribute [local instance] MvPolynomial.gradedAlgebra

theorem cubicSectionRelationIdeal_isHomogeneous {τ γ : ℂ}
    (hτ : τ ≠ 0) (hτnorm : ‖τ‖ < 1) (hγ : γ ≠ 0)
    (b : Fin 3 → Nagata.W08.automorphicSections τ 3 γ) :
    (polynomialRelationIdeal (fun i => (b i).val)).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ) := by
  intro n P hP
  have hcomp (D : DirectSum.Decomposition
      (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ)) :
      (D.decompose' P n : MvPolynomial (Fin 3) ℂ) = MvPolynomial.homogeneousComponent n P := by
    rw [Subsingleton.elim D MvPolynomial.decomposition,
      MvPolynomial.decomposition.decompose'_apply]
  rw [← DirectSum.Decomposition.decompose'_eq, hcomp]
  exact homogeneousComponent_mem_cubicSectionRelationIdeal hτ hτnorm hγ b P hP n

end Nagata.Workers.W25

end

section

namespace Nagata.Workers.W25

theorem exists_actual_cubic_mem_relationIdeal {τ : ℝ}
    (hτ : 0 < τ) (hτone : τ < 1) {γ : ℂ} (hγ : γ ≠ 0)
    (b : Fin 3 → Nagata.W08.automorphicSections (τ : ℂ) 3 γ) :
    ∃ P : MvPolynomial (Fin 3) ℂ, P ≠ 0 ∧ P.IsHomogeneous 3 ∧
      P ∈ polynomialRelationIdeal (fun i => (b i).val) := by
  let := Nagata.Workers.W10.automorphicSection_finite hτ hτone
    (show (0 : ℤ) < 9 by decide) (pow_ne_zero 3 hγ)
  apply exists_cubic_mem_relationIdeal b
  rw [Nagata.Workers.W10.automorphicSection_finrank hτ hτone
    (show (0 : ℤ) < 9 by decide) (pow_ne_zero 3 hγ)]
  decide

theorem actualCubicSectionRelationIdeal_ne_bot {τ : ℝ}
    (hτ : 0 < τ) (hτone : τ < 1) {γ : ℂ} (hγ : γ ≠ 0)
    (b : Fin 3 → Nagata.W08.automorphicSections (τ : ℂ) 3 γ) :
    polynomialRelationIdeal (fun i => (b i).val) ≠ ⊥ := by
  obtain ⟨P, hP, _, hmem⟩ := exists_actual_cubic_mem_relationIdeal hτ hτone hγ b
  intro hzero
  rw [hzero, Ideal.mem_bot] at hmem
  exact hP hmem

end Nagata.Workers.W25

end

section

/-! Algebraic composition from two independent quotient coordinates to a
principal relation ideal. The independence input is explicit at this intermediate
interface and is to be discharged using the actual section basis. -/
namespace Nagata.Workers.W25
attribute [local instance] MvPolynomial.gradedAlgebra

theorem exists_relation_generator_of_independent_quotient {τ : ℝ}
    (hτ : 0 < τ) (hτone : τ < 1) {γ : ℂ} (hγ : γ ≠ 0)
    (b : Fin 3 → Nagata.W08.automorphicSections (τ : ℂ) 3 γ)
    (hind : AlgebraicIndependent ℂ (fun i : Fin 2 =>
      Ideal.Quotient.mk (polynomialRelationIdeal (fun j => (b j).val))
        (MvPolynomial.X i.castSucc))) :
    ∃ G : MvPolynomial (Fin 3) ℂ,
      Prime G ∧ G.IsHomogeneous G.totalDegree ∧
      0 < G.totalDegree ∧ G.totalDegree ≤ 3 ∧
      polynomialRelationIdeal (fun i => (b i).val) = Ideal.span {G} := by
  let I := polynomialRelationIdeal (fun i => (b i).val)
  let : I.IsPrime := cubicSectionRelationIdeal_isPrime b
  have hheight : I.height ≤ 1 :=
    Nagata.W04.Dimension.height_le_one_of_independent_quotient I hind
  have hτne : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hτ)
  have hτnorm : ‖(τ : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ] using hτone
  obtain ⟨G, hprime, hhom, hpos, hI⟩ :=
    Nagata.Workers.W30.homogeneous_height_one_prime_generator I
      (actualCubicSectionRelationIdeal_ne_bot hτ hτone hγ b) hheight
      (cubicSectionRelationIdeal_isHomogeneous hτne hτnorm hγ b)
  obtain ⟨P, hP, hPdegree, hPmem⟩ := exists_actual_cubic_mem_relationIdeal hτ hτone hγ b
  have hdvd : G ∣ P := Ideal.mem_span_singleton.mp (hI ▸ hPmem)
  have hle := MvPolynomial.totalDegree_le_of_dvd_of_isDomain hdvd hP
  rw [hPdegree.totalDegree hP] at hle
  exact ⟨G, hprime, hhom, hpos, hle, hI⟩

end Nagata.Workers.W25

end

section

/-! Actual principal relation ideal of a basis of three automorphic sections.
Binary factorization, analytic primeness, automorphic homogeneity, and quotient
localization discharge every algebraic independence/height assumption. Exact
cubic degree and smoothness remain separate geometric steps. -/
namespace Nagata.Workers.W25
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actualBasis_binaryCoordinates_algebraicIndependent {τ γ : ℂ}
    (hτ : τ ≠ 0) (hτnorm : ‖τ‖ < 1) (hγ : γ ≠ 0)
    (b : Module.Basis (Fin 3) ℂ (Nagata.W08.automorphicSections τ 3 γ)) :
    AlgebraicIndependent ℂ (fun i : Fin 2 =>
      Ideal.Quotient.mk (polynomialRelationIdeal (fun j => (b j).val))
        (MvPolynomial.X i.castSucc)) := by
  apply Nagata.W02.algebraicIndependent_quotient_of_no_linear_relation Fin.castSucc
    (cubicSectionRelationIdeal_isPrime b)
    (cubicSectionRelationIdeal_isHomogeneous hτ hτnorm hγ b)
  intro a c hrel
  exact basis_pair_linear_relation_trivial b 0 1 (by decide) a c hrel

theorem exists_actual_relation_generator {τ : ℝ}
    (hτ : 0 < τ) (hτone : τ < 1) {γ : ℂ} (hγ : γ ≠ 0)
    (b : Module.Basis (Fin 3) ℂ (Nagata.W08.automorphicSections (τ : ℂ) 3 γ)) :
    ∃ G : MvPolynomial (Fin 3) ℂ,
      Prime G ∧ G.IsHomogeneous G.totalDegree ∧
      0 < G.totalDegree ∧ G.totalDegree ≤ 3 ∧
      polynomialRelationIdeal (fun i => (b i).val) = Ideal.span {G} := by
  apply exists_relation_generator_of_independent_quotient hτ hτone hγ b
  apply actualBasis_binaryCoordinates_algebraicIndependent
    (Complex.ofReal_ne_zero.mpr (ne_of_gt hτ)) _ hγ b
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ] using hτone

/-- Exact pointwise kernel description for a proved prime homogeneous generator. -/
theorem exists_actual_relation_generator_with_noncancellation {τ : ℝ}
    (hτ : 0 < τ) (hτone : τ < 1) {γ : ℂ} (hγ : γ ≠ 0)
    (b : Module.Basis (Fin 3) ℂ (Nagata.W08.automorphicSections (τ : ℂ) 3 γ)) :
    ∃ G : MvPolynomial (Fin 3) ℂ,
      Prime G ∧ G.IsHomogeneous G.totalDegree ∧
      0 < G.totalDegree ∧ G.totalDegree ≤ 3 ∧
      polynomialRelationIdeal (fun i => (b i).val) = Ideal.span {G} ∧
      ∀ P : MvPolynomial (Fin 3) ℂ, ¬ G ∣ P →
        ∃ z : ℂ, z ≠ 0 ∧ MvPolynomial.eval (fun i => (b i).val z) P ≠ 0 := by
  obtain ⟨G, hG, hhom, hpos, hle, hI⟩ := exists_actual_relation_generator hτ hτone hγ b
  exact ⟨G, hG, hhom, hpos, hle, hI,
    fun P hP => exists_eval_ne_zero_of_not_dvd_relation_generator _ G hI P hP⟩

end Nagata.Workers.W25

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_LineIntersections
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Projective line intersections, singular intersections, and binary roots
-/

section

noncomputable section
namespace Nagata.Workers.W14

 theorem polynomial_zero_of_two_roots {K : Type*} [Field K]
    (P : Polynomial K) {t : K} (ht : t ≠ 0)
    (hdeg : P.natDegree ≤ 1) (hzero : P.eval 0 = 0) (htzero : P.eval t = 0) : P = 0 := by
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
    (f := ![0,t])
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> assumption
  · simpa using Nat.lt_succ_of_le hdeg

 theorem polynomial_zero_of_double_zero_and_root {K : Type*} [Field K]
    (P : Polynomial K) {t : K} (ht : t ≠ 0) (hdeg : P.natDegree ≤ 2)
    (hzero : P.eval 0 = 0) (hderiv : P.derivative.eval 0 = 0)
    (htzero : P.eval t = 0) : P = 0 := by
  obtain ⟨Q,rfl⟩ := (Polynomial.X_dvd_iff (f := P)).mpr (by rw [Polynomial.coeff_zero_eq_eval_zero]; exact hzero)
  by_cases hQ : Q = 0
  · simp [hQ]
  have hqdeg : Q.natDegree ≤ 1 := by
    rw [Polynomial.natDegree_X_mul hQ] at hdeg
    omega
  have hqzero : Q.eval 0 = 0 := by
    simpa [Polynomial.derivative_mul] using hderiv
  have hqt : Q.eval t = 0 := by
    simpa [ht] using htzero
  have := polynomial_zero_of_two_roots Q ht hqdeg hqzero hqt
  exact False.elim (hQ this)

end Nagata.Workers.W14

end
end

section

/-! Binary homogeneous root counting in the affine parameter [1:t], retaining
the point at infinity [0:1] by its top-coefficient equation. -/
noncomputable section
namespace Nagata.Workers.W14
open scoped BigOperators

 theorem binaryAtOne_eq_sum (F : MvPolynomial (Fin 2) ℂ) :
    binaryAtOne F = ∑ u ∈ F.support, Polynomial.C (F.coeff u) * Polynomial.X ^ u 1 := by
  classical
  rw [binaryAtOne, MvPolynomial.eval₂_eq']
  apply Finset.sum_congr rfl
  intro u _
  simp

 theorem binaryAtOne_eval (F : MvPolynomial (Fin 2) ℂ) (t : ℂ) :
    (binaryAtOne F).eval t = MvPolynomial.eval ![1,t] F := by
  simp [binaryAtOne_eq_sum, MvPolynomial.eval_eq', Polynomial.eval_finsetSum]

 theorem binaryAtOne_natDegree_le {F : MvPolynomial (Fin 2) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) : (binaryAtOne F).natDegree ≤ d := by
  classical
  rw [binaryAtOne_eq_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro u hu
  apply (Polynomial.natDegree_C_mul_X_pow_le (F.coeff u) (u 1)).trans
  rw [hF.degree_eq_sum_deg_support hu]
  by_cases hz : u 1 = 0
  · simp [hz]
  · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hz)

 theorem binaryAtOne_coeff_degree {F : MvPolynomial (Fin 2) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) :
    (binaryAtOne F).coeff d = MvPolynomial.eval ![0,1] F := by
  classical
  rw [binaryAtOne_eq_sum, Polynomial.finsetSum_coeff, MvPolynomial.eval_eq']
  apply Finset.sum_congr rfl
  intro u hu
  have hu' : u 0 + u 1 = d := by
    have hh := hF.degree_eq_sum_deg_support hu
    change d = u.sum (fun _ n => n) at hh
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hh
    simpa [Fin.sum_univ_two] using hh.symm
  by_cases h0 : u 0 = 0
  · have h1 : u 1 = d := by omega
    simp [h0,h1]
  · have h1 : u 1 ≠ d := by omega
    simp [h0,Ne.symm h1]

 theorem binaryAtOne_eq_zero_imp {F : MvPolynomial (Fin 2) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) (hzero : binaryAtOne F = 0) : F = 0 := by
  have hmul : MvPolynomial.X 0 * F = 0 := by
    apply ((MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).mul hF).eq_zero_of_forall_eval_eq_zero
    intro x
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_X]
    by_cases hx : x 0 = 0
    · simp [hx]
    · have hcoords : ![1, x 1 / x 0] = fun i : Fin 2 => (x 0)⁻¹ * x i := by
        funext i
        fin_cases i <;> simp [hx,div_eq_mul_inv,mul_comm]
      have hval := binaryAtOne_eval F (x 1 / x 0)
      rw [hzero, Polynomial.eval_zero, hcoords,
        Nagata.W16.homogeneous_eval_scale hF] at hval
      have hz := (mul_eq_zero.mp hval.symm).resolve_left (pow_ne_zero d (inv_ne_zero hx))
      rw [hz,mul_zero]
  exact (mul_eq_zero.mp hmul).resolve_left (MvPolynomial.X_ne_zero 0)

 theorem binaryAtOne_normalized_zero {F : MvPolynomial (Fin 2) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) {a b : ℂ} (ha : a ≠ 0)
    (hz : MvPolynomial.eval ![a,b] F = 0) : (binaryAtOne F).eval (b/a) = 0 := by
  rw [binaryAtOne_eval]
  have hcoords : ![1,b/a] = fun i : Fin 2 => a⁻¹ * ![a,b] i := by
    funext i
    fin_cases i <;> simp [ha,div_eq_mul_inv,mul_comm]
  rw [hcoords,Nagata.W16.homogeneous_eval_scale hF, hz,mul_zero]

 theorem binaryAtOne_derivative (F : MvPolynomial (Fin 2) ℂ) :
    (binaryAtOne F).derivative = binaryAtOne (MvPolynomial.pderiv 1 F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [binaryAtOne]
  | add P Q hP hQ => simpa [binaryAtOne] using congrArg₂ (· + ·) hP hQ
  | mul_X P i hP =>
    fin_cases i <;> simp_all [binaryAtOne, Polynomial.derivative_mul]
    ring

 theorem binary_zero_of_three_projective_roots {F : MvPolynomial (Fin 2) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) (hd : d ≤ 2) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h0 : MvPolynomial.eval ![1,0] F = 0)
    (hinfty : MvPolynomial.eval ![0,1] F = 0)
    (hab : MvPolynomial.eval ![a,b] F = 0) : F = 0 := by
  apply binaryAtOne_eq_zero_imp hF
  apply polynomial_zero_of_two_roots (binaryAtOne F) (div_ne_zero hb ha)
  · have hdeg := Polynomial.natDegree_le_pred (binaryAtOne_natDegree_le hF)
      ((binaryAtOne_coeff_degree hF).trans hinfty)
    omega
  · simpa only [binaryAtOne_eval] using h0
  · exact binaryAtOne_normalized_zero hF ha hab

 theorem binary_cubic_zero_of_singular_and_three_roots {F : MvPolynomial (Fin 2) ℂ}
    (hF : F.IsHomogeneous 3) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h0 : MvPolynomial.eval ![1,0] F = 0)
    (hinfty : MvPolynomial.eval ![0,1] F = 0)
    (hab : MvPolynomial.eval ![a,b] F = 0)
    (hsing : MvPolynomial.eval ![1,0] (MvPolynomial.pderiv 1 F) = 0) : F = 0 := by
  apply binaryAtOne_eq_zero_imp hF
  apply polynomial_zero_of_double_zero_and_root (binaryAtOne F) (div_ne_zero hb ha)
  · exact Polynomial.natDegree_le_pred (binaryAtOne_natDegree_le hF)
      ((binaryAtOne_coeff_degree hF).trans hinfty)
  · simpa only [binaryAtOne_eval] using h0
  · simpa only [binaryAtOne_derivative,binaryAtOne_eval] using hsing
  · exact binaryAtOne_normalized_zero hF ha hab

end Nagata.Workers.W14

end
end

section

noncomputable section
namespace Nagata.Workers.W14
open Nagata.ProjectiveGeometry Nagata.W01

/-- A degree-at-most-two homogeneous equation vanishing at three distinct
points on an actual projective line contains that line as a polynomial factor. -/
theorem homogeneous_line_dvd_of_three_projective_zeros
    (L Q : MvPolynomial (Fin 3) ℂ) {d : ℕ}
    (hL : L.IsHomogeneous 1) (hne : L ≠ 0) (hQ : Q.IsHomogeneous d) (hd : d ≤ 2)
    (p : Fin 3 → PlanePoint) (hinj : Function.Injective p)
    (hLzero : ∀ i, MvPolynomial.eval (p i).rep L = 0)
    (hQzero : ∀ i, MvPolynomial.eval (p i).rep Q = 0) : L ∣ Q := by
  obtain ⟨b,a,c,hb0,hb1,ha,hc,hp0,hp1,hp2,hchange⟩ :=
    exists_homogeneous_line_normalization L hL hne (p 0) (p 1) (p 2)
      (fun h => (by decide : (0 : Fin 3) ≠ 1) (hinj h))
      (fun h => (by decide : (2 : Fin 3) ≠ 0) (hinj h))
      (fun h => (by decide : (2 : Fin 3) ≠ 1) (hinj h))
      (hLzero 0) (hLzero 1) (hLzero 2)
  rw [← basisPolynomialChange_dvd_iff b L Q, hchange]
  apply coordinateLine_dvd_of_restriction_zero
  apply binary_zero_of_three_projective_roots
    (coordinateLineRestriction_homogeneous ((basisPolynomialChange_homogeneous_iff b Q d).mpr hQ))
    hd ha hc
  · rw [coordinateLineRestriction_eval]
    change MvPolynomial.eval ![1,0,0] (basisPolynomialChange b Q) = 0
    rw [basisPolynomialChange_eval_at_coordinates b Q (p 0) _ hp0]
    exact hQzero 0
  · rw [coordinateLineRestriction_eval]
    change MvPolynomial.eval ![0,1,0] (basisPolynomialChange b Q) = 0
    rw [basisPolynomialChange_eval_at_coordinates b Q (p 1) _ hp1]
    exact hQzero 1
  · rw [coordinateLineRestriction_eval]
    change MvPolynomial.eval ![a,c,0] (basisPolynomialChange b Q) = 0
    rw [basisPolynomialChange_eval_at_coordinates b Q (p 2) _ hp2]
    exact hQzero 2

end Nagata.Workers.W14

end
end

section

noncomputable section
namespace Nagata.Workers.W14
open Nagata.ProjectiveGeometry Nagata.W01

theorem homogeneous_line_dvd_cubic_of_singular_three_projective_zeros
    (L Q : MvPolynomial (Fin 3) ℂ)
    (hL : L.IsHomogeneous 1) (hne : L ≠ 0) (hQ : Q.IsHomogeneous 3)
    (p : Fin 3 → PlanePoint) (hinj : Function.Injective p)
    (hLzero : ∀ i, MvPolynomial.eval (p i).rep L = 0)
    (hQzero : ∀ i, MvPolynomial.eval (p i).rep Q = 0)
    (hsing : ∀ j, MvPolynomial.eval (p 0).rep (MvPolynomial.pderiv j Q) = 0) : L ∣ Q := by
  obtain ⟨b,a,c,hb0,hb1,ha,hc,hp0,hp1,hp2,hchange⟩ :=
    exists_homogeneous_line_normalization L hL hne (p 0) (p 1) (p 2)
      (fun h => (by decide : (0 : Fin 3) ≠ 1) (hinj h))
      (fun h => (by decide : (2 : Fin 3) ≠ 0) (hinj h))
      (fun h => (by decide : (2 : Fin 3) ≠ 1) (hinj h))
      (hLzero 0) (hLzero 1) (hLzero 2)
  rw [← basisPolynomialChange_dvd_iff b L Q, hchange]
  apply coordinateLine_dvd_of_restriction_zero
  apply binary_cubic_zero_of_singular_and_three_roots
    (coordinateLineRestriction_homogeneous ((basisPolynomialChange_homogeneous_iff b Q 3).mpr hQ))
    ha hc
  · rw [coordinateLineRestriction_eval]
    change MvPolynomial.eval ![1,0,0] (basisPolynomialChange b Q) = 0
    rw [basisPolynomialChange_eval_at_coordinates b Q (p 0) _ hp0]
    exact hQzero 0
  · rw [coordinateLineRestriction_eval]
    change MvPolynomial.eval ![0,1,0] (basisPolynomialChange b Q) = 0
    rw [basisPolynomialChange_eval_at_coordinates b Q (p 1) _ hp1]
    exact hQzero 1
  · rw [coordinateLineRestriction_eval]
    change MvPolynomial.eval ![a,c,0] (basisPolynomialChange b Q) = 0
    rw [basisPolynomialChange_eval_at_coordinates b Q (p 2) _ hp2]
    exact hQzero 2
  · apply basis_line_partial_zero_of_singular
    intro i
    rw [hb0]
    exact hsing i

end Nagata.Workers.W14

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_CubicEquations
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Degree, prime divisors, and universality of cubic equations; Regularity of the image of the cubic embedding
-/

section

/-! A nonunit divisor of a prime equation is itself an equation. This supplies
an algebraic degree exclusion without assuming projective image algebraicity. -/
namespace Nagata.W03
open Nagata.Workers.W25

/-- Vanishing at one actual vector makes a polynomial a nonunit. -/
theorem polynomial_not_isUnit_of_eval_zero
    (L : MvPolynomial (Fin 3) ℂ) (v : Fin 3 → ℂ)
    (hv : MvPolynomial.eval v L = 0) : ¬ IsUnit L := by
  intro hL
  exact (hL.map (MvPolynomial.eval v)).ne_zero hv

/-- A nonunit divisor of a prime relation vanishes on the whole parameter domain. -/
theorem prime_relation_divisor_mem
    (s : Fin 3 → ℂ → ℂ) (G L : MvPolynomial (Fin 3) ℂ)
    (hG : Prime G) (hrel : G ∈ polynomialRelationIdeal s)
    (hL : ¬ IsUnit L) (hdiv : L ∣ G) : L ∈ polynomialRelationIdeal s := by
  have hassoc : Associated G L := (hG.irreducible.dvd_iff.mp hdiv).resolve_left hL
  obtain ⟨Q, hQ⟩ := hassoc.dvd
  rw [hQ]
  exact Ideal.mul_mem_right _ _ hrel

/-- A prime relation cannot be divisible by a polynomial which has one zero
but also has a witnessed nonzero value on the parameterized image. -/
theorem prime_relation_not_dvd_of_zero_and_nonzero
    (s : Fin 3 → ℂ → ℂ) (G L : MvPolynomial (Fin 3) ℂ)
    (hG : Prime G) (hrel : G ∈ polynomialRelationIdeal s)
    (v : Fin 3 → ℂ) (hv : MvPolynomial.eval v L = 0)
    (hw : ∃ z : ℂ, z ≠ 0 ∧ MvPolynomial.eval (fun i => s i z) L ≠ 0) :
    ¬ L ∣ G := by
  intro hdiv
  have hmem := prime_relation_divisor_mem s G L hG hrel
    (polynomial_not_isUnit_of_eval_zero L v hv) hdiv
  obtain ⟨z, hz, hwz⟩ := hw
  exact hwz ((mem_polynomialRelationIdeal s L).mp hmem z hz)

end Nagata.W03

end

section

noncomputable section
namespace Nagata.W03
open Nagata.Workers.W25 Nagata.W07 Nagata.W08 Nagata.W21 Nagata.W16
open Nagata.ProjectiveGeometry

/-- Every prescribed image point lies on a three-point line that cannot divide
a prime equation of the actual section map. -/
theorem actual_prime_relation_threePointLine {τ : ℝ}
    (hτ : 0 < τ) (hτone : τ < 1) {γ : ℂ} (hγ : γ ≠ 0)
    (G : MvPolynomial (Fin 3) ℂ) (hG : Prime G)
    (hhom : G.IsHomogeneous G.totalDegree)
    (hrel : G ∈ polynomialRelationIdeal
      (fun i => (actualCubicBasis hτ hτone hγ i).val))
    (q : TorusPoint (cubicPeriod hτ)) :
    ∃ (L : MvPolynomial (Fin 3) ℂ) (p : Fin 3 → PlanePoint),
      L ≠ 0 ∧ L.IsHomogeneous 1 ∧ Function.Injective p ∧
      p 0 = actualCubicMap hτ hτone hγ q ∧
      (∀ i, MvPolynomial.eval (p i).rep L = 0) ∧
      (∀ i, MvPolynomial.eval (p i).rep G = 0) ∧ ¬ L ∣ G := by
  obtain ⟨L, p, hL, hLhom, hinj, hp0, himg, hLzero, hw⟩ :=
    exists_threePointLine_through_image hτ hτone hγ q
  refine ⟨L, p, hL, hLhom, hinj, hp0, hLzero, ?_, ?_⟩
  · intro i
    obtain ⟨qi, hqi⟩ := himg i
    rw [← hqi]
    exact cubicTorusMap_on_curve (cubicPeriod hτ) (actualCubicBasis hτ hτone hγ)
      (fun _ hz => actualCubic_eval_kernel_dimension hτ hτone hγ hz)
      ⟨G, hhom, hG.ne_zero⟩ ((mem_polynomialRelationIdeal _ _).mp hrel) qi
  · exact prime_relation_not_dvd_of_zero_and_nonzero _ G L hG hrel
      (p 0).rep (hLzero 0) hw

end Nagata.W03

end
end

section

noncomputable section
namespace Nagata.W03
open Nagata.Workers.W25 Nagata.W07 Nagata.W08 Nagata.W21

/-- A prime homogeneous equation of the actual complete section map, with
total degree at most three, has total degree exactly three. -/
theorem actual_prime_relation_totalDegree_eq_three {τ : ℝ}
    (hτ : 0 < τ) (hτone : τ < 1) {γ : ℂ} (hγ : γ ≠ 0)
    (G : MvPolynomial (Fin 3) ℂ) (hG : Prime G)
    (hhom : G.IsHomogeneous G.totalDegree) (hle : G.totalDegree ≤ 3)
    (hrel : G ∈ polynomialRelationIdeal
      (fun i => (actualCubicBasis hτ hτone hγ i).val)) :
    G.totalDegree = 3 := by
  by_contra hne
  have hsmall : G.totalDegree ≤ 2 := by omega
  obtain ⟨L, p, hL, hLhom, hinj, _, hLzero, hGzero, hnotdiv⟩ :=
    actual_prime_relation_threePointLine hτ hτone hγ G hG hhom hrel
      (torusPointMk (cubicPeriod hτ) 1)
  exact hnotdiv (Nagata.Workers.W14.homogeneous_line_dvd_of_three_projective_zeros
    L G hLhom hL hhom hsmall p hinj hLzero hGzero)

/-- The pointwise ideal of all polynomial relations of the actual section map
is generated by a genuine prime homogeneous cubic of exact total degree three. -/
theorem exists_actual_prime_cubic_generator {τ : ℝ}
    (hτ : 0 < τ) (hτone : τ < 1) {γ : ℂ} (hγ : γ ≠ 0) :
    ∃ G : MvPolynomial (Fin 3) ℂ,
      Prime G ∧ G.IsHomogeneous 3 ∧ G.totalDegree = 3 ∧
      polynomialRelationIdeal
        (fun i => (actualCubicBasis hτ hτone hγ i).val) = Ideal.span {G} ∧
      (∀ z : ℂ, z ≠ 0 →
        MvPolynomial.eval (cubicEvaluationVector (actualCubicBasis hτ hτone hγ) z) G = 0) ∧
      (∀ P : MvPolynomial (Fin 3) ℂ, ¬ G ∣ P →
        ∃ z : ℂ, z ≠ 0 ∧
          MvPolynomial.eval (cubicEvaluationVector (actualCubicBasis hτ hτone hγ) z) P ≠ 0) := by
  obtain ⟨G, hG, hhom, _, hle, hI, hnoncancel⟩ :=
    exists_actual_relation_generator_with_noncancellation hτ hτone hγ
      (actualCubicBasis hτ hτone hγ)
  have hrel : G ∈ polynomialRelationIdeal
      (fun i => (actualCubicBasis hτ hτone hγ i).val) := by
    rw [hI]
    exact Ideal.subset_span (Set.mem_singleton G)
  have hdegree := actual_prime_relation_totalDegree_eq_three hτ hτone hγ G hG hhom hle hrel
  have hhom3 : G.IsHomogeneous 3 := by simpa only [hdegree] using hhom
  exact ⟨G, hG, hhom3, hdegree, hI,
    (mem_polynomialRelationIdeal _ _).mp hrel, hnoncancel⟩

end Nagata.W03

end
end

section

namespace Nagata.W21
open Nagata.W03 Nagata.Workers.W25 Nagata.W07 Nagata.W08

 theorem actual_prime_cubic_regular_at_image {τ : ℝ}
    (hτ : 0 < τ) (hτone : τ < 1) {γ : ℂ} (hγ : γ ≠ 0)
    (G : MvPolynomial (Fin 3) ℂ) (hG : Prime G)
    (hhom : G.IsHomogeneous 3) (hdegree : G.totalDegree = 3)
    (hrel : G ∈ polynomialRelationIdeal
      (fun i => (actualCubicBasis hτ hτone hγ i).val))
    (q : TorusPoint (cubicPeriod hτ)) :
    ∃ j, MvPolynomial.eval (actualCubicMap hτ hτone hγ q).rep
      (MvPolynomial.pderiv j G) ≠ 0 := by
  by_contra hsing
  push Not at hsing
  obtain ⟨L,p,hL,hLhom,hinj,hp0,hLzero,hGzero,hnotdiv⟩ :=
    actual_prime_relation_threePointLine hτ hτone hγ G hG
      (by simpa only [hdegree] using hhom) hrel q
  apply hnotdiv
  apply Nagata.Workers.W14.homogeneous_line_dvd_cubic_of_singular_three_projective_zeros
    L G hLhom hL hhom p hinj hLzero hGzero
  intro j
  rw [hp0]
  exact hsing j

/-- A genuine prime cubic with the exact relation ideal, noncancellation, and
nonzero homogeneous gradient at every actual section evaluation vector. -/
 theorem exists_actual_regular_prime_cubic {τ : ℝ}
    (hτ : 0 < τ) (hτone : τ < 1) {γ : ℂ} (hγ : γ ≠ 0) :
    ∃ G : MvPolynomial (Fin 3) ℂ,
      Prime G ∧ G.IsHomogeneous 3 ∧ G.totalDegree = 3 ∧
      polynomialRelationIdeal
        (fun i => (actualCubicBasis hτ hτone hγ i).val) = Ideal.span {G} ∧
      (∀ z : ℂ, z ≠ 0 →
        MvPolynomial.eval (cubicEvaluationVector (actualCubicBasis hτ hτone hγ) z) G = 0) ∧
      (∀ z : ℂ, z ≠ 0 → ∃ j,
        MvPolynomial.eval (cubicEvaluationVector (actualCubicBasis hτ hτone hγ) z)
          (MvPolynomial.pderiv j G) ≠ 0) ∧
      (∀ P : MvPolynomial (Fin 3) ℂ, ¬ G ∣ P → ∃ z : ℂ, z ≠ 0 ∧
        MvPolynomial.eval (cubicEvaluationVector (actualCubicBasis hτ hτone hγ) z) P ≠ 0) := by
  obtain ⟨G,hG,hhom,hdegree,hI,hzero,hnoncancel⟩ :=
    exists_actual_prime_cubic_generator hτ hτone hγ
  refine ⟨G,hG,hhom,hdegree,hI,hzero,?_,hnoncancel⟩
  intro z hz
  apply (actualCubicMap_gradient_iff hτ hτone hγ G hhom (Units.mk0 z hz)).mp
  apply actual_prime_cubic_regular_at_image hτ hτone hγ G hG hhom hdegree
  rw [hI]
  exact Ideal.subset_span (Set.mem_singleton G)

end Nagata.W21

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_MarkedDisplacements
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
attribute [-simp] _root_.OAI.Nagata.W06.TorusConfiguration.actualMarkedVector_right
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Nonintegral displacements in global and marked theta products; Assembly of marked smooth cubic configurations; Distinct torus configurations at a fixed period
-/

section

/-!
# Actual marked theta product and the nine-zero/q-Pi displacement list
-/
noncomputable section
namespace Nagata.W06.TorusConfiguration
open Nagata.Workers.W05
open Nagata.W21
open scoped BigOperators

theorem complexPeriod_norm_lt_one {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) : ‖(τ : ℂ)‖ < 1 := by
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ] using hτ1

/-- Noncollision with the nine quotient points implies nonvanishing of the actual Pi. -/
theorem markedPi_ne_zero_of_torus_avoidance {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1)
    (xi : Fin 9 → ℝ) (z : ℂˣ)
    (havoid : ∀ i, torusPointMk (positivePeriod τ hτ) z ≠
      torusPointMk (positivePeriod τ hτ) (rayPoint τ (xi i))) :
    markedPi τ xi (z : ℂ) ≠ 0 := by
  intro hz
  obtain ⟨i, k, hk⟩ := (markedThetaProduct_eq_zero_iff (complexPeriod_norm_lt_one hτ hτ1)
    (Complex.ofReal_ne_zero.mpr (ne_of_gt hτ))
    (fun i : Fin 9 => (rayPoint τ (xi i)).ne_zero) z.ne_zero).mp hz
  apply havoid i
  apply Eq.symm
  apply Quotient.sound
  apply (torusOrbitSetoid_iff_coe (positivePeriod τ hτ) (rayPoint τ (xi i)) z).mpr
  exact ⟨k, by simpa only [positivePeriod, Units.val_mk0, mul_comm] using hk⟩

theorem moving_avoids_fixed_of_tuple_injective {τ : ℝ} (hτ : 0 < τ)
    (x0 : ℝ) (xi : Fin 9 → ℝ) {q : ℕ} (ξ : Fin q → ℂ)
    (hinj : Function.Injective (torusTuple τ hτ x0 xi ξ)) (i : Fin 9) (j : Fin q) :
    torusChart τ hτ x0 (ξ j) ≠ torusPointMk (positivePeriod τ hτ) (rayPoint τ (xi i)) := by
  intro h
  have hi : (finSumFinEquiv : Fin 9 ⊕ Fin q ≃ Fin (9 + q)) (Sum.inr j) =
      finSumFinEquiv (Sum.inl i) := by
    apply hinj
    rw [torusTuple_right, torusTuple_left]
    exact h
  have hs := (finSumFinEquiv : Fin 9 ⊕ Fin q ≃ Fin (9 + q)).injective hi
  cases hs

theorem markedPi_ne_zero_moving {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1)
    (x0 : ℝ) (xi : Fin 9 → ℝ) {q : ℕ} (ξ : Fin q → ℂ)
    (hinj : Function.Injective (torusTuple τ hτ x0 xi ξ)) (j : Fin q) :
    markedPi τ xi (chartPoint τ x0 (ξ j) : ℂ) ≠ 0 :=
  markedPi_ne_zero_of_torus_avoidance hτ hτ1 xi (chartPoint τ x0 (ξ j))
    (fun i => moving_avoids_fixed_of_tuple_injective hτ x0 xi ξ hinj i j)

end Nagata.W06.TorusConfiguration

end
end

section

/-! The manuscript requires the marked-point construction separately for every
0<τ<1. The disk may depend on τ; no limiting restriction is imposed here. -/
noncomputable section
namespace Nagata.W06.TorusConfiguration
open Nagata.Workers.W05 Nagata.W21

/-- Every fixed genuine period admits a disk for all finite moving configurations. -/
theorem exists_disk_for_fixed_period {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1)
    (xi : Fin 9 → ℝ) (hxi : Function.Injective xi)
    (hxi_bounds : ∀ i, 0 < xi i ∧ xi i < 1 / 2) :
    ∃ R : ℝ, 0 < R ∧ ∀ (q : ℕ) (ξ : Fin q → ℂ),
      Function.Injective ξ → (∀ j, ‖ξ j‖ < R) →
      Function.Injective (torusTuple τ hτ (1 / 2) xi ξ) ∧
        ∀ j, markedPi τ xi (chartPoint τ (1 / 2) (ξ j) : ℂ) ≠ 0 := by
  have hlogpos : 0 < |Real.log τ| := abs_pos.mpr (ne_of_lt (Real.log_neg hτ hτ1))
  have hgap : 0 < markedGap (1 / 2) xi := by
    apply markedGap_pos
    intro i
    have h := hxi_bounds i
    constructor <;> linarith
  let R := min (Real.pi / 4) (min (|Real.log τ| / 4)
    (markedGap (1 / 2) xi * |Real.log τ| / 2))
  have hR : 0 < R := lt_min (div_pos Real.pi_pos (by norm_num))
    (lt_min (div_pos hlogpos (by norm_num))
      (div_pos (mul_pos hgap hlogpos) (by norm_num)))
  have hRpi : R < Real.pi / 2 :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.pi_pos])
  have hRlog : R ≤ |Real.log τ| / 4 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hRgap : R ≤ markedGap (1 / 2) xi * |Real.log τ| / 2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨R, hR, ?_⟩
  intro q ξ hξ hξR
  have hinj := torusTuple_injective hτ hτ1 xi hxi hxi_bounds hR hRpi
    (by linarith) (by nlinarith [mul_pos hgap hlogpos]) ξ hξ hξR
  exact ⟨hinj, fun j => markedPi_ne_zero_moving hτ hτ1 (1 / 2) xi ξ hinj j⟩

end Nagata.W06.TorusConfiguration

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_NecessarySections
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Necessary section data for normal polynomials; Polynomial multiplicity and compatibility at nine marked points; Nonzero loci of sections
-/

section

namespace Nagata.CoefficientSpaces
open Nagata.Workers.W28 Filter Topology

/-- The assembled actual polynomial has exactly the normal polynomial's ordinary
local analytic multiplicity after the genuine fibre change away from the divisor. -/
theorem transformed_polynomial_order_iff
    (F G : Polynomial (ℂ → ℂ)) (N m : ℕ)
    (hF : ∀ j, N < j → F.coeff j = 0) (hG : ∀ j, N < j → G.coeff j = 0)
    (P : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hP : AnalyticOnNhd ℂ P U) (hne : ∀ z ∈ U, P z ≠ 0)
    (hfactor : ∀ j, ∀ z ∈ U, P z ^ m * G.coeff j z = P z ^ j * F.coeff j z)
    (x : ℂ × ℂ) (hx : x.1 ∈ U) :
    HasAnalyticOrderAtLeast (𝕜 := ℂ) (fun y : ℂ × ℂ => scalarExpression G y.1 y.2) x m ↔
    HasAnalyticOrderAtLeast (𝕜 := ℂ) (fun y : ℂ × ℂ => scalarExpression F y.1 y.2)
      (x.1, P x.1 * x.2) m := by
  have he : (fun y : ℂ × ℂ => scalarExpression G y.1 y.2) =ᶠ[𝓝 x]
      (fun y : ℂ × ℂ => (P y.1 ^ m)⁻¹ * scalarExpression F y.1 (P y.1 * y.2)) := by
    filter_upwards [(hU.preimage continuous_fst).mem_nhds hx] with y hy
    have hs := scalarExpression_transform F G N m hF hG P y.1 y.2
      (fun j => hfactor j y.1 hy)
    rw [← hs, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero m (hne y.1 hy)), one_mul]
  have hc := Nagata.FiberCoordinateChange.order_preserved_by_fibre_substitution
    P U hU hP hne (fun y : ℂ × ℂ => scalarExpression F y.1 y.2) x hx m
  constructor
  · intro h
    exact hc.mp (h.congr he)
  · intro h
    exact (hc.mpr h).congr he.symm

end Nagata.CoefficientSpaces

end

section

namespace Nagata.CoefficientSpaces
open scoped BigOperators
open Nagata.Workers.W28

/-- The actual necessary-W implication from the normal polynomial. It uses the
nine marked coefficient orders and the source multiplicities at all moving points.
The source normal-specialization theorem must supply precisely these inputs. -/
theorem necessary_W_of_normal_polynomial {ι : Type*} {τ L : ℂ}
    (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (hL : L ≠ 0)
    (a : Fin 9 → ℂ) (ha : ∀ i, a i ≠ 0)
    (hdisjoint : Pairwise (fun i j => ∀ k : ℤ, a i ≠ a j * τ ^ k))
    (d : ℤ) (m : ℕ) (F : Polynomial (ℂ → ℂ)) (hneF : F ≠ 0)
    (hbound : ∀ j : ℕ, (d / 3).toNat < j → F.coeff j = 0)
    (hsource : ∀ j : ℕ, F.coeff j ∈ Nagata.W08.automorphicSections τ
      (3 * (d - 3 * (j : ℤ))) (L ^ (d - 3 * (j : ℤ))))
    (hmarked : ∀ j : ℕ, j ≤ (d / 3).toNat → j ≤ m → ∀ i : Fin 9,
      ((m - j : ℕ) : ℕ∞) ≤ analyticOrderAt (F.coeff j) (a i))
    (U : Set ℂ) (hU : IsOpen U) (hU0 : ∀ z ∈ U, z ≠ 0)
    (hUP : ∀ z ∈ U, (nineThetaSection hτ hτ0 a ha).val z ≠ 0)
    (p : ι → ℂ × ℂ) (hp : ∀ i, (p i).1 ∈ U)
    (hmoving : ∀ i, HasAnalyticOrderAtLeast (𝕜 := ℂ)
      (fun y : ℂ × ℂ => scalarExpression F y.1 y.2)
      ((p i).1, (nineThetaSection hτ hτ0 a ha).val (p i).1 * (p i).2) m) :
    ∃ G : polynomialSections τ L (∏ i, -a i) d (m : ℤ)
        (nineThetaSection hτ hτ0 a ha).val,
      G ≠ 0 ∧ ∀ i, HasAnalyticOrderAtLeast (𝕜 := ℂ)
        (fun y : ℂ × ℂ => scalarExpression G.val y.1 y.2) (p i) m := by
  obtain ⟨G, hfactor, hne⟩ := exists_marked_transformed_polynomial hτ hτ0 hL a ha
    hdisjoint d m F hbound hsource hmarked
  refine ⟨G, hne hneF, ?_⟩
  intro i
  apply (transformed_polynomial_order_iff F G.val ((d / 3).toNat) m hbound G.property.1
    (nineThetaSection hτ hτ0 a ha).val U hU
    (fun z hz => Nagata.W08.automorphicSection_analyticAt _ (hU0 z hz)) hUP
    (fun j z hz => hfactor j z (hU0 z hz)) (p i) (hp i)).mpr
  exact hmoving i

end Nagata.CoefficientSpaces

end

section

namespace Nagata.CoefficientSpaces

/-- The actual marked section in necessary-W and in the source basis is the
same function, including its prescribed value at the omitted origin. -/
theorem nineThetaSection_ray_eq {τ : ℝ} (hpos : 0 < τ) (hlt : τ < 1)
    (hτ : ‖(τ : ℂ)‖ < 1) (hτ0 : (τ : ℂ) ≠ 0) (ξ : Fin 9 → ℝ)
    (ha : ∀ i, ((τ ^ ξ i : ℝ) : ℂ) ≠ 0) :
    (nineThetaSection hτ hτ0 (fun i => ((τ ^ ξ i : ℝ) : ℂ)) ha).val =
      (Nagata.W22.rayMarkedSection hpos hlt ξ).val := rfl

end Nagata.CoefficientSpaces

end

section

namespace Nagata.CoefficientSpaces
open Filter Topology

/-- Zero extension at the omitted origin does not obstruct the actual open
nonvanishing locus on the covering plane. -/
theorem isOpen_sectionNonzeroLocus {τ γ : ℂ} {n : ℤ}
    (P : Nagata.W08.automorphicSections τ n γ) : IsOpen (sectionNonzeroLocus P) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  exact (eventually_ne_nhds hz.1).and
    ((P.property.2.1 z hz.1).continuousAt.eventually_ne hz.2)

end Nagata.CoefficientSpaces

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_UniversalSections
attribute [-simp] _root_.OAI.Nagata.W06.TorusConfiguration.sourceCoordinateSections_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Nonzero necessary sections, marked Taylor orders, and local smooth constructions; Automorphic normal polynomials on curves and smooth curves
-/

section

namespace Nagata.CoefficientSpaces
open scoped BigOperators
open Nagata.Workers.W28

/-- The actual necessary-W implication from the normal polynomial. It uses the
nine marked coefficient orders and the source multiplicities at all moving points.
The source normal-specialization theorem must supply precisely these inputs. -/
theorem necessary_W_at_nonzero_points {ι : Type*} {τ L : ℂ}
    (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (hL : L ≠ 0)
    (a : Fin 9 → ℂ) (ha : ∀ i, a i ≠ 0)
    (hdisjoint : Pairwise (fun i j => ∀ k : ℤ, a i ≠ a j * τ ^ k))
    (d : ℤ) (m : ℕ) (F : Polynomial (ℂ → ℂ)) (hneF : F ≠ 0)
    (hbound : ∀ j : ℕ, (d / 3).toNat < j → F.coeff j = 0)
    (hsource : ∀ j : ℕ, F.coeff j ∈ Nagata.W08.automorphicSections τ
      (3 * (d - 3 * (j : ℤ))) (L ^ (d - 3 * (j : ℤ))))
    (hmarked : ∀ j : ℕ, j ≤ (d / 3).toNat → j ≤ m → ∀ i : Fin 9,
      ((m - j : ℕ) : ℕ∞) ≤ analyticOrderAt (F.coeff j) (a i))
    (p : ι → ℂ × ℂ) (hp0 : ∀ i, (p i).1 ≠ 0)
    (hpP : ∀ i, (nineThetaSection hτ hτ0 a ha).val (p i).1 ≠ 0)
    (hmoving : ∀ i, HasAnalyticOrderAtLeast (𝕜 := ℂ)
      (fun y : ℂ × ℂ => scalarExpression F y.1 y.2)
      ((p i).1, (nineThetaSection hτ hτ0 a ha).val (p i).1 * (p i).2) m) :
    ∃ G : polynomialSections τ L (∏ i, -a i) d (m : ℤ)
        (nineThetaSection hτ hτ0 a ha).val,
      G ≠ 0 ∧ ∀ i, HasAnalyticOrderAtLeast (𝕜 := ℂ)
        (fun y : ℂ × ℂ => scalarExpression G.val y.1 y.2) (p i) m := by
  exact necessary_W_of_normal_polynomial hτ hτ0 hL a ha hdisjoint d m F hneF
    hbound hsource hmarked (sectionNonzeroLocus (nineThetaSection hτ hτ0 a ha))
    (isOpen_sectionNonzeroLocus _) (fun _ hz => hz.1) (fun _ hz => hz.2)
    p (fun i => ⟨hp0 i, hpP i⟩) hmoving

end Nagata.CoefficientSpaces

end

section

namespace Nagata.CoefficientSpaces
open scoped BigOperators
open Nagata.Workers.W28

/-- The actual necessary-W implication from the normal polynomial. It uses the
nine marked coefficient orders and the source multiplicities at all moving points.
The source normal-specialization theorem must supply precisely these inputs. -/
theorem necessary_W_of_normal_Taylor_orders {ι : Type*} {τ L : ℂ}
    (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (hL : L ≠ 0)
    (a : Fin 9 → ℂ) (ha : ∀ i, a i ≠ 0)
    (hdisjoint : Pairwise (fun i j => ∀ k : ℤ, a i ≠ a j * τ ^ k))
    (d : ℤ) (m : ℕ) (F : Polynomial (ℂ → ℂ)) (hneF : F ≠ 0)
    (hbound : ∀ j : ℕ, (d / 3).toNat < j → F.coeff j = 0)
    (hsource : ∀ j : ℕ, F.coeff j ∈ Nagata.W08.automorphicSections τ
      (3 * (d - 3 * (j : ℤ))) (L ^ (d - 3 * (j : ℤ))))
    (hfixed : ∀ i : Fin 9, HasAnalyticOrderAtLeast (𝕜 := ℂ)
      (fun y : ℂ × ℂ => scalarExpression F y.1 y.2) (a i, 0) m)
    (p : ι → ℂ × ℂ) (hp0 : ∀ i, (p i).1 ≠ 0)
    (hpP : ∀ i, (nineThetaSection hτ hτ0 a ha).val (p i).1 ≠ 0)
    (hmoving : ∀ i, HasAnalyticOrderAtLeast (𝕜 := ℂ)
      (fun y : ℂ × ℂ => scalarExpression F y.1 y.2)
      ((p i).1, (nineThetaSection hτ hτ0 a ha).val (p i).1 * (p i).2) m) :
    ∃ G : polynomialSections τ L (∏ i, -a i) d (m : ℤ)
        (nineThetaSection hτ hτ0 a ha).val,
      G ≠ 0 ∧ ∀ i, HasAnalyticOrderAtLeast (𝕜 := ℂ)
        (fun y : ℂ × ℂ => scalarExpression G.val y.1 y.2) (p i) m := by
  exact necessary_W_at_nonzero_points hτ hτ0 hL a ha hdisjoint d m F hneF hbound
    hsource (fun j _ _ i => Nagata.W18.scalar_coefficient_order F (a i) m j (hfixed i))
    p hp0 hpP hmoving

end Nagata.CoefficientSpaces

end

section

namespace Nagata.CoefficientSpaces
open scoped BigOperators
open Nagata.Workers.W17 Nagata.Workers.W28

/-- The complete actual necessary-W transformation from an ambient polynomial
normal section restricted by genuine degree-three coordinate sections. The
nonzero restriction is a genuine polynomial inequality. -/
theorem necessary_W_of_nonzero_ambient_restriction {ι σ : Type*} {τ L : ℂ}
    (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (hL : L ≠ 0)
    (a : Fin 9 → ℂ) (ha : ∀ i, a i ≠ 0)
    (hdisjoint : Pairwise (fun i j => ∀ k : ℤ, a i ≠ a j * τ ^ k))
    (d m : ℕ) (X : σ → Nagata.W08.automorphicSections τ 3 L)
    (F : Polynomial (MvPolynomial σ ℂ))
    (hhom : ∀ j, (F.coeff j).IsHomogeneous (d - 3 * j))
    (hbound : ∀ j, d / 3 < j → F.coeff j = 0)
    (hneF : restrictedNormalPolynomial (fun i => (X i).val) F ≠ 0)
    (hfixed : ∀ i : Fin 9, HasAnalyticOrderAtLeast (𝕜 := ℂ)
      (ambientNormalScalar (fun i => (X i).val) F) (a i, 0) m)
    (p : ι → ℂ × ℂ) (hp0 : ∀ i, (p i).1 ≠ 0)
    (hpP : ∀ i, (nineThetaSection hτ hτ0 a ha).val (p i).1 ≠ 0)
    (hmoving : ∀ i, HasAnalyticOrderAtLeast (𝕜 := ℂ)
      (ambientNormalScalar (fun i => (X i).val) F)
      ((p i).1, (nineThetaSection hτ hτ0 a ha).val (p i).1 * (p i).2) m) :
    ∃ G : polynomialSections τ L (∏ i, -a i) (d : ℤ) (m : ℤ)
        (nineThetaSection hτ hτ0 a ha).val,
      G ≠ 0 ∧ ∀ i, HasAnalyticOrderAtLeast (𝕜 := ℂ)
        (fun y : ℂ × ℂ => scalarExpression G.val y.1 y.2) (p i) m := by
  have hd : ((d : ℤ) / 3).toNat = d / 3 := by omega
  refine necessary_W_of_normal_Taylor_orders hτ hτ0 hL a ha hdisjoint (d : ℤ) m
    (restrictedNormalPolynomial (fun i => (X i).val) F)
    hneF ?_
    (restrictedNormalPolynomial_source_sections hτ0 X F d hhom hbound) ?_ p hp0 hpP ?_
  · rw [hd]
    exact restrictedNormalPolynomial_bound _ F _ hbound
  · intro i
    exact (restrictedNormalPolynomial_order_iff _ F (a i, 0) (ha i) m).mpr (hfixed i)
  · intro i
    exact (restrictedNormalPolynomial_order_iff _ F
      ((p i).1, (nineThetaSection hτ hτ0 a ha).val (p i).1 * (p i).2) (hp0 i) m).mpr (hmoving i)

end Nagata.CoefficientSpaces

end

section

namespace Nagata.Workers.W17
open Nagata.Workers.W28 Nagata.ProjectiveGeometry

theorem universalSupport_normal_polynomial_on_smooth_automorphic_curve
    {r d : ℕ} {m : Fin r → ℕ} {τ L : ℂ}
    (hU : Nagata.W13.UniversalSupport r d m)
    (G : MvPolynomial (Fin 3) ℂ) (hG : G.IsHomogeneous 3)
    (X : Fin 3 → Nagata.W08.automorphicSections τ 3 L)
    (hrelations : Nagata.Workers.W25.polynomialRelationIdeal (fun a => (X a).val) =
      Ideal.span ({G} : Set _))
    (chart : Fin r → Fin 3) (z w : Fin r → ℂ)
    (hz : ∀ b, z b ≠ 0) (hc : ∀ b, (X (chart b)).val (z b) ≠ 0)
    (hbase : Function.Injective (fun b => chartPoint₂ (chart b)
      (planeCoordinate (normalizedCurvePoint (fun a => (X a).val) (chart b) (z b)))))
    (hdifferential : ∀ b, polynomialGradient (Nagata.W27.directChartHom (chart b) G)
      (normalizedCurvePoint (fun a => (X a).val) (chart b) (z b)) ≠ 0) :
    ∃ F : Polynomial (MvPolynomial (Fin 3) ℂ),
      (∀ n, (F.coeff n).IsHomogeneous (d-3*n)) ∧
      (∀ n, d/3 < n → F.coeff n = 0) ∧
      restrictedNormalPolynomial (fun a => (X a).val) F ≠ 0 ∧
      ∀ b, HasAnalyticOrderAtLeast (𝕜 := ℂ)
        (Nagata.CoefficientSpaces.ambientNormalScalar (fun a => (X a).val) F)
        (z b,w b) (m b) := by
  have hmem : G ∈ Nagata.Workers.W25.polynomialRelationIdeal (fun a => (X a).val) := by
    rw [hrelations]
    exact Ideal.subset_span (by simp)
  have heq := (Nagata.Workers.W25.mem_polynomialRelationIdeal _ G).mp hmem
  obtain ⟨F,hhom,hweight,hne,horder⟩ :=
    universalSupport_smooth_covering_normal_polynomial hU G 3 hG (by decide)
      (fun a => (X a).val) chart z w hz hc
      (fun b a => Nagata.W08.automorphicSection_analyticAt (X a) (hz b)) heq hbase hdifferential
  refine ⟨F,hhom,?_,restrictedNormalPolynomial_ne_zero_of_principal_relations
    (fun a => (X a).val) G hrelations F hne,horder⟩
  intro n hn
  by_contra hh
  have hw := hweight n hh
  omega

end Nagata.Workers.W17

end

section

namespace Nagata.CoefficientSpaces
open scoped BigOperators
open Nagata.Workers.W17 Nagata.Workers.W28 Nagata.ProjectiveGeometry

theorem universalSupport_necessary_W_smooth {q d m : ℕ} {τ L : ℂ}
    (hU : Nagata.W13.UniversalSupport (9 + q) d (fun _ => m))
    (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (hL : L ≠ 0)
    (a : Fin 9 → ℂ) (ha : ∀ i, a i ≠ 0)
    (hdisjoint : Pairwise (fun i j => ∀ k : ℤ, a i ≠ a j * τ ^ k))
    (p : Fin q → ℂ × ℂ) (hp0 : ∀ i, (p i).1 ≠ 0)
    (hpP : ∀ i, (nineThetaSection hτ hτ0 a ha).val (p i).1 ≠ 0)
    (C : MvPolynomial (Fin 3) ℂ) (hC : C.IsHomogeneous 3)
    (X : Fin 3 → Nagata.W08.automorphicSections τ 3 L)
    (hrelations : Nagata.Workers.W25.polynomialRelationIdeal (fun i => (X i).val) =
      Ideal.span ({C} : Set _))
    (chart : Fin (9 + q) → Fin 3)
    (hc : ∀ b, (X (chart b)).val (markedNormalBase a p b) ≠ 0)
    (hbase : Function.Injective (fun b => chartPoint₂ (chart b)
      (planeCoordinate (normalizedCurvePoint (fun i => (X i).val) (chart b)
        (markedNormalBase a p b)))))
    (hdifferential : ∀ b, polynomialGradient (Nagata.W27.directChartHom (chart b) C)
      (normalizedCurvePoint (fun i => (X i).val) (chart b) (markedNormalBase a p b)) ≠ 0) :
    ∃ G : polynomialSections τ L (∏ i, -a i) (d : ℤ) (m : ℤ)
        (nineThetaSection hτ hτ0 a ha).val,
      G ≠ 0 ∧ ∀ i, HasAnalyticOrderAtLeast (𝕜 := ℂ)
        (fun y : ℂ × ℂ => scalarExpression G.val y.1 y.2) (p i) m := by
  have hz : ∀ b, markedNormalBase a p b ≠ 0 := by
    intro b
    refine Fin.addCases ?_ ?_ b
    · intro i
      simpa only [markedNormalBase, Fin.addCases_left] using ha i
    · intro i
      simpa only [markedNormalBase, Fin.addCases_right] using hp0 i
  obtain ⟨F,hhom,hbound,hne,horders⟩ := universalSupport_normal_polynomial_on_smooth_automorphic_curve
    hU C hC X hrelations chart (markedNormalBase a p)
    (markedNormalFibre (nineThetaSection hτ hτ0 a ha).val p) hz hc hbase hdifferential
  refine necessary_W_of_nonzero_ambient_restriction hτ hτ0 hL a ha hdisjoint d m X F
    hhom hbound hne ?_ p hp0 hpP ?_
  · intro i
    simpa only [markedNormalBase, markedNormalFibre, Fin.addCases_left] using
      horders (Fin.castAdd q i)
  · intro i
    simpa only [markedNormalBase, markedNormalFibre, Fin.addCases_right] using
      horders (Fin.natAdd 9 i)

end Nagata.CoefficientSpaces

end

section

namespace Nagata.CoefficientSpaces
open scoped BigOperators
open Nagata.Workers.W17 Nagata.Workers.W28 Nagata.ProjectiveGeometry

/-- The genuine universal-support necessary-W conclusion in the actual local
logarithmic scalar coordinates used by the collision and jet maps. -/
theorem universalSupport_necessary_W_smooth_local {q d m : ℕ} {τ L : ℂ}
    (hU : Nagata.W13.UniversalSupport (9 + q) d (fun _ => m))
    (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (hL : L ≠ 0)
    (a : Fin 9 → ℂ) (ha : ∀ i, a i ≠ 0)
    (hdisjoint : Pairwise (fun i j => ∀ k : ℤ, a i ≠ a j * τ ^ k))
    (z₀ : ℂ) (hz₀ : z₀ ≠ 0) (ξ : Fin q → ℂ)
    (hpP : ∀ i, (nineThetaSection hτ hτ0 a ha).val ((logarithmicPoints z₀ ξ) i).1 ≠ 0)
    (C : MvPolynomial (Fin 3) ℂ) (hC : C.IsHomogeneous 3)
    (X : Fin 3 → Nagata.W08.automorphicSections τ 3 L)
    (hrelations : Nagata.Workers.W25.polynomialRelationIdeal (fun i => (X i).val) =
      Ideal.span ({C} : Set _))
    (chart : Fin (9 + q) → Fin 3)
    (hc : ∀ b, (X (chart b)).val (markedNormalBase a (logarithmicPoints z₀ ξ) b) ≠ 0)
    (hbase : Function.Injective (fun b => chartPoint₂ (chart b)
      (planeCoordinate (normalizedCurvePoint (fun i => (X i).val) (chart b)
        (markedNormalBase a (logarithmicPoints z₀ ξ) b)))))
    (hdifferential : ∀ b, polynomialGradient (Nagata.W27.directChartHom (chart b) C)
      (normalizedCurvePoint (fun i => (X i).val) (chart b) (markedNormalBase a (logarithmicPoints z₀ ξ) b)) ≠ 0) :
    ∃ G : polynomialSections τ L (∏ i, -a i) (d : ℤ) (m : ℤ)
        (nineThetaSection hτ hτ0 a ha).val,
      G ≠ 0 ∧ ∀ i, HasAnalyticOrderAtLeast (𝕜 := ℂ)
        (fun y : ℂ × ℂ => Nagata.W20.localScalar G z₀ y.1 y.2) (ξ i, 0) m := by
  obtain ⟨G,hG,horder⟩ := universalSupport_necessary_W_smooth hU hτ hτ0 hL a ha hdisjoint
    (logarithmicPoints z₀ ξ) (fun i => mul_ne_zero hz₀ (Complex.exp_ne_zero (ξ i)))
    hpP C hC X hrelations chart hc hbase hdifferential
  refine ⟨G,hG,fun i => ?_⟩
  exact localScalar_order_of_cover_order G z₀ (ξ i) (horder i)

end Nagata.CoefficientSpaces

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_GeometricCollision
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Collision for geometric section families and necessary sections
-/

section

/-! Exact fixed-τ source collision from universal support and concrete cubic
chart geometry. The common marked-point disk and Pi nonvanishing are supplied
by the proved fixed-period configuration construction, not by caller assumptions. -/
noncomputable section
namespace Nagata.W20
open scoped BigOperators Topology
open Nagata.Workers.W12 Nagata.Workers.W10 Nagata.CoefficientSpaces
open Nagata.Workers.W17 Nagata.Workers.W28 Nagata.ProjectiveGeometry
open Nagata.FiniteExponents

/-- Equality of the actual source marked section with the actual marked product
on the common exponential chart. -/
theorem source_markedPi_cover_eq {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    (marks : Fin 9 → ℝ) (x0 : ℝ) (x : ℂ) :
    (Nagata.W22.rayMarkedSection hτ hτone marks).val
      (tauPower τ x0 * Complex.exp x) =
    Nagata.W06.TorusConfiguration.markedPi τ marks
      (Nagata.Workers.W05.chartPoint τ x0 x : ℂ) := by
  have hz : tauPower τ x0 * Complex.exp x ≠ 0 :=
    mul_ne_zero (tauPower_ne_zero hτ x0) (Complex.exp_ne_zero x)
  unfold Nagata.W22.rayMarkedSection
  rw [Nagata.W08.markedThetaSection_apply _ _ _ _ hz]
  unfold Nagata.W06.TorusConfiguration.markedPi
  simp only [Nagata.Workers.W05.chartPoint_eq_real_rpow hτ,
    Nagata.Workers.W05.rayPoint_eq_real_rpow hτ, tauPower]

/-- The actual marked ray lifts occupy pairwise disjoint period orbits. -/
theorem source_marked_orbits_disjoint {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    (marks : Fin 9 → ℝ) (hinj : Function.Injective marks)
    (hb : ∀ i, 0 < marks i ∧ marks i < 1 / 2) :
    Pairwise (fun i j => ∀ k : ℤ,
      ((τ ^ marks i : ℝ) : ℂ) ≠ ((τ ^ marks j : ℝ) : ℂ) * (τ : ℂ) ^ k) := by
  intro i j hij k he
  apply hij
  apply hinj
  have heq : Nagata.W21.torusPointMk (Nagata.Workers.W05.positivePeriod τ hτ)
      (Nagata.Workers.W05.rayPoint τ (marks j)) =
      Nagata.W21.torusPointMk (Nagata.Workers.W05.positivePeriod τ hτ)
        (Nagata.Workers.W05.rayPoint τ (marks i)) := by
    apply Quotient.sound
    apply (Nagata.W21.torusOrbitSetoid_iff_coe _ _ _).mpr
    refine ⟨k, ?_⟩
    simpa only [Nagata.Workers.W05.rayPoint_eq_real_rpow hτ,
      Nagata.Workers.W05.positivePeriod, Units.val_mk0, mul_comm] using he
  have hj : marks j ∈ Set.Ioo (0 : ℝ) 1 := ⟨(hb j).1, by linarith [(hb j).2]⟩
  have hi : marks i ∈ Set.Ioo (0 : ℝ) 1 := ⟨(hb i).1, by linarith [(hb i).2]⟩
  exact (Nagata.W06.TorusConfiguration.rayTorusPoint_injective_on_unit_interval
    hτ hτone hj hi heq).symm

end Nagata.W20

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_MarkedCubic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Marked cubic charts, multipliers, coordinate compatibility, and smooth geometry
-/

section

noncomputable section
namespace Nagata.W06.TorusConfiguration
open Nagata.Workers.W05 Nagata.W07 Nagata.W21 Nagata.ProjectiveGeometry Nagata.W16

/-- The actual selected evaluation vector represents the actual projective point. -/
theorem actualMarkedPoint_eq_mk {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    (η x0 : ℝ) (xi : Fin 9 → ℝ) {q : ℕ} (ξ : Fin q → ℂ) (t : Fin (9 + q)) :
    actualMarkedPoint hτ hτone η x0 xi ξ t =
      Projectivization.mk ℂ (actualMarkedVector hτ hτone η x0 xi ξ t)
        (actualMarkedVector_ne_zero hτ hτone η x0 xi ξ t) := rfl

theorem actualMarkedPoint_injective {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    (η x0 : ℝ) (xi : Fin 9 → ℝ) {q : ℕ} (ξ : Fin q → ℂ)
    (hinj : Function.Injective (torusTuple τ hτ x0 xi ξ)) :
    Function.Injective (actualMarkedPoint hτ hτone η x0 xi ξ) :=
  (actualCubicMap_injective hτ hτone (rayPoint τ η).ne_zero).comp hinj

end Nagata.W06.TorusConfiguration

end
end

section

/-! Exact actual cubic coordinate functions and affine normal-chart input.
The partial derivative needed for a normal chart is deliberately not asserted. -/
noncomputable section
namespace Nagata.W06.TorusConfiguration
open Nagata.Workers.W05 Nagata.W07 Nagata.W08 Nagata.W21 Nagata.ProjectiveGeometry
open Nagata.Workers.W17 Nagata.Workers.W28

theorem actualMarkedChart_nonzero {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    (η x0 : ℝ) (xi : Fin 9 → ℝ) {q : ℕ} (ξ : Fin q → ℂ) (t : Fin (9 + q)) :
    actualCoordinateFunctions hτ hτone η (actualMarkedChart hτ hτone η x0 xi ξ t)
      (coverTuple τ x0 xi ξ t : ℂ) ≠ 0 :=
  Classical.choose_spec (exists_actualMarkedChart hτ hτone η x0 xi ξ t)

theorem actualNormalizedPoint_coordinates {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    (η x0 : ℝ) (xi : Fin 9 → ℝ) {q : ℕ} (ξ : Fin q → ℂ) (t : Fin (9 + q)) (c : Fin 3) :
    planeCoordinate (normalizedCurvePoint (actualCoordinateFunctions hτ hτone η) c
      (coverTuple τ x0 xi ξ t : ℂ)) =
      chartCoordinates₂ c (actualMarkedPoint hτ hτone η x0 xi ξ t) := by
  funext a
  rw [actualMarkedPoint_eq_mk]
  change (if a = 0 then _ else _) =
    chartCoordinates c (Projectivization.mk ℂ _ _) (chartIndexEquiv c a)
  rw [chartCoordinates_mk]
  fin_cases a <;> rfl

/-- The normalized point has precisely the actual projective image; any valid
chart may be used, including a chart chosen later for a nonzero normal derivative. -/
theorem actualNormalizedPoint_eq {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    (η x0 : ℝ) (xi : Fin 9 → ℝ) {q : ℕ} (ξ : Fin q → ℂ) (t : Fin (9 + q)) (c : Fin 3)
    (hc : actualCoordinateFunctions hτ hτone η c (coverTuple τ x0 xi ξ t : ℂ) ≠ 0) :
    chartPoint₂ c (planeCoordinate (normalizedCurvePoint (actualCoordinateFunctions hτ hτone η) c
      (coverTuple τ x0 xi ξ t : ℂ))) = actualMarkedPoint hτ hτone η x0 xi ξ t := by
  rw [actualNormalizedPoint_coordinates]
  apply chartPoint₂_chartCoordinates₂
  rw [actualMarkedPoint_eq_mk]
  exact (mk_rep_coordinate_ne_zero_iff _ _ c).mpr hc

theorem actualNormalizedConfiguration_injective {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    (η x0 : ℝ) (xi : Fin 9 → ℝ) {q : ℕ} (ξ : Fin q → ℂ)
    (hinj : Function.Injective (torusTuple τ hτ x0 xi ξ))
    (chart : Fin (9 + q) → Fin 3)
    (hc : ∀ t, actualCoordinateFunctions hτ hτone η (chart t) (coverTuple τ x0 xi ξ t : ℂ) ≠ 0) :
    Function.Injective (fun t => chartPoint₂ (chart t)
      (planeCoordinate (normalizedCurvePoint (actualCoordinateFunctions hτ hτone η) (chart t)
        (coverTuple τ x0 xi ξ t : ℂ)))) := by
  simpa only [actualNormalizedPoint_eq hτ hτone η x0 xi ξ _ _ (hc _)] using
    actualMarkedPoint_injective hτ hτone η x0 xi ξ hinj

end Nagata.W06.TorusConfiguration

end
end

section

noncomputable section
namespace Nagata.W06.TorusConfiguration
open Nagata.Workers.W05 Nagata.Workers.W17 Nagata.Workers.W28 Nagata.ProjectiveGeometry

/-- The chosen containing chart has a genuine nonzero polynomial differential. -/
theorem actualMarkedChart_gradient {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    (η x0 : ℝ) (xi : Fin 9 → ℝ) {q : ℕ} (ξ : Fin q → ℂ)
    (G : MvPolynomial (Fin 3) ℂ) (hG : G.IsHomogeneous 3)
    (hzero : ∀ z : ℂ, z ≠ 0 → MvPolynomial.eval
      (fun i => actualCoordinateFunctions hτ hτone η i z) G = 0)
    (hgrad : ∀ z : ℂ, z ≠ 0 → ∃ j, MvPolynomial.eval
      (fun i => actualCoordinateFunctions hτ hτone η i z) (MvPolynomial.pderiv j G) ≠ 0)
    (t : Fin (9 + q)) :
    polynomialGradient (Nagata.W27.directChartHom (actualMarkedChart hτ hτone η x0 xi ξ t) G)
      (normalizedCurvePoint (actualCoordinateFunctions hτ hτone η)
        (actualMarkedChart hτ hτone η x0 xi ξ t) (coverTuple τ x0 xi ξ t : ℂ)) ≠ 0 :=
  Nagata.Workers.W25.normalizedCurvePoint_gradient_ne_zero hG
    (actualMarkedChart hτ hτone η x0 xi ξ t) (actualCoordinateFunctions hτ hτone η)
    (coverTuple τ x0 xi ξ t : ℂ) (actualMarkedChart_nonzero hτ hτone η x0 xi ξ t)
    (hzero _ (coverTuple τ x0 xi ξ t).ne_zero)
    (hgrad _ (coverTuple τ x0 xi ξ t).ne_zero)

/-- The exact simultaneous chart package for actual normal specialization:
nonzero denominator, distinct projective base points, nonzero actual differential. -/
theorem actualMarked_smooth_chart_data {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    (η x0 : ℝ) (xi : Fin 9 → ℝ) {q : ℕ} (ξ : Fin q → ℂ)
    (hinj : Function.Injective (torusTuple τ hτ x0 xi ξ))
    (G : MvPolynomial (Fin 3) ℂ) (hG : G.IsHomogeneous 3)
    (hzero : ∀ z : ℂ, z ≠ 0 → MvPolynomial.eval
      (fun i => actualCoordinateFunctions hτ hτone η i z) G = 0)
    (hgrad : ∀ z : ℂ, z ≠ 0 → ∃ j, MvPolynomial.eval
      (fun i => actualCoordinateFunctions hτ hτone η i z) (MvPolynomial.pderiv j G) ≠ 0) :
    (∀ t, actualCoordinateFunctions hτ hτone η (actualMarkedChart hτ hτone η x0 xi ξ t)
      (coverTuple τ x0 xi ξ t : ℂ) ≠ 0) ∧
    Function.Injective (fun t => chartPoint₂ (actualMarkedChart hτ hτone η x0 xi ξ t)
      (planeCoordinate (normalizedCurvePoint (actualCoordinateFunctions hτ hτone η)
        (actualMarkedChart hτ hτone η x0 xi ξ t) (coverTuple τ x0 xi ξ t : ℂ)))) ∧
    (∀ t, polynomialGradient
      (Nagata.W27.directChartHom (actualMarkedChart hτ hτone η x0 xi ξ t) G)
      (normalizedCurvePoint (actualCoordinateFunctions hτ hτone η)
        (actualMarkedChart hτ hτone η x0 xi ξ t) (coverTuple τ x0 xi ξ t : ℂ)) ≠ 0) := by
  refine ⟨actualMarkedChart_nonzero hτ hτone η x0 xi ξ, ?_, ?_⟩
  · exact actualNormalizedConfiguration_injective hτ hτone η x0 xi ξ hinj
      (actualMarkedChart hτ hτone η x0 xi ξ) (actualMarkedChart_nonzero hτ hτone η x0 xi ξ)
  · exact actualMarkedChart_gradient hτ hτone η x0 xi ξ G hG hzero hgrad

end Nagata.W06.TorusConfiguration

end
end

section

noncomputable section
namespace Nagata.W06.TorusConfiguration
open Nagata.Workers.W05 Nagata.Workers.W10 Nagata.W08 Nagata.CoefficientSpaces
open scoped BigOperators

/-- Both finite indexing conventions list exactly the same nonzero covering lifts. -/
theorem markedNormalBase_eq_coverTuple {τ : ℝ} (hτ : 0 < τ)
    (marks : Fin 9 → ℝ) (x0 : ℝ) {q : ℕ} (ξ : Fin q → ℂ) (b : Fin (9 + q)) :
    markedNormalBase (fun i => ((τ ^ marks i : ℝ) : ℂ))
      (logarithmicPoints (tauPower τ x0) ξ) b = (coverTuple τ x0 marks ξ b : ℂ) := by
  refine Fin.addCases ?_ ?_ b
  · intro i
    have he := coverTuple_left τ x0 marks ξ i
    rw [finSumFinEquiv_apply_left] at he
    rw [he]
    simp only [markedNormalBase, Fin.addCases_left, rayPoint_eq_real_rpow hτ]
  · intro j
    have he := coverTuple_right τ x0 marks ξ j
    rw [finSumFinEquiv_apply_right] at he
    rw [he]
    simp only [markedNormalBase, Fin.addCases_right, logarithmicPoints,
      chartPoint_eq_real_rpow hτ, tauPower]

end Nagata.W06.TorusConfiguration

end
end

section

noncomputable section
namespace Nagata.W06.TorusConfiguration
open Nagata.Workers.W05 Nagata.Workers.W10 Nagata.Workers.W17 Nagata.Workers.W28
open Nagata.W07 Nagata.W21 Nagata.ProjectiveGeometry Nagata.CoefficientSpaces
open scoped BigOperators

/-- One actual regular cubic and actual source-typed coordinate space supply all
marked configurations. Distinctness is the only tuple condition; the fixed-period
disk theorem proves it for every distinct tuple sufficiently near zero. -/
theorem exists_actual_source_smooth_geometry {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    (marks : Fin 9 → ℝ) (a : ℝ) :
    ∃ C : MvPolynomial (Fin 3) ℂ, Prime C ∧ C.IsHomogeneous 3 ∧
      ∃ X : Fin 3 → Nagata.W08.automorphicSections (τ : ℂ) 3
          (tauPower τ (((∑ i, marks i) + a) / 3)),
        Nagata.Workers.W25.polynomialRelationIdeal (fun i => (X i).val) = Ideal.span ({C} : Set _) ∧
        ∀ (q : ℕ) (ξ : Fin q → ℂ),
          Function.Injective (torusTuple τ hτ (1 / 2) marks ξ) →
          ∃ chart : Fin (9 + q) → Fin 3,
            (∀ b, (X (chart b)).val
              (markedNormalBase (fun i => ((τ ^ marks i : ℝ) : ℂ))
                (logarithmicPoints (tauPower τ (1 / 2)) ξ) b) ≠ 0) ∧
            Function.Injective (fun b => chartPoint₂ (chart b)
              (planeCoordinate (normalizedCurvePoint (fun i => (X i).val) (chart b)
                (markedNormalBase (fun i => ((τ ^ marks i : ℝ) : ℂ))
                  (logarithmicPoints (tauPower τ (1 / 2)) ξ) b)))) ∧
            (∀ b, polynomialGradient (Nagata.W27.directChartHom (chart b) C)
              (normalizedCurvePoint (fun i => (X i).val) (chart b)
                (markedNormalBase (fun i => ((τ ^ marks i : ℝ) : ℂ))
                  (logarithmicPoints (tauPower τ (1 / 2)) ξ) b)) ≠ 0) := by
  let η : ℝ := ((∑ i, marks i) + a) / 3
  obtain ⟨C, hCprime, hChom, hCdegree, hrel, hzero, hgrad, hnoncancel⟩ :=
    exists_actual_regular_prime_cubic hτ hτone (rayPoint τ η).ne_zero
  refine ⟨C, hCprime, hChom, sourceCoordinateSections hτ hτone marks a, ?_, ?_⟩
  · exact hrel
  · intro q ξ hinj
    refine ⟨actualMarkedChart hτ hτone η (1 / 2) marks ξ, ?_⟩
    have hdata := actualMarked_smooth_chart_data hτ hτone η (1 / 2) marks ξ hinj C hChom hzero hgrad
    simpa only [sourceCoordinateSections_val, markedNormalBase_eq_coverTuple hτ,
      η] using hdata

end Nagata.W06.TorusConfiguration

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_FixedCurveSections
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Necessary-section constructions for fixed smooth curves
-/

section

noncomputable section
namespace Nagata.CoefficientSpaces
open scoped BigOperators Topology
open Nagata.W20 Nagata.Workers.W12 Nagata.Workers.W10 Nagata.CoefficientSpaces
open Nagata.Workers.W17 Nagata.Workers.W28 Nagata.ProjectiveGeometry

/-- Genuine universal-support specialization, transported to the exact Wτ used
by the source basis and collision map, with all scalar identifications discharged. -/
theorem source_necessary_W_of_smooth_cubic_geometry {q d m : ℕ} {τ : ℝ}
    (hτ : 0 < τ) (hτone : τ < 1)
    (hUniversal : Nagata.W13.UniversalSupport (9 + q) d (fun _ => m))
    (marks : Fin 9 → ℝ) (a x0 : ℝ)
    (hdisjoint : Pairwise (fun i j => ∀ k : ℤ,
      ((τ ^ marks i : ℝ) : ℂ) ≠ ((τ ^ marks j : ℝ) : ℂ) * (τ : ℂ) ^ k))
    (ξ : Fin q → ℂ)
    (hpP : ∀ i, (Nagata.W22.rayMarkedSection hτ hτone marks).val
      (tauPower τ x0 * Complex.exp (ξ i)) ≠ 0)
    (C : MvPolynomial (Fin 3) ℂ) (hC : C.IsHomogeneous 3)
    (X : Fin 3 → Nagata.W08.automorphicSections (τ : ℂ) 3
      (tauPower τ (((∑ i, marks i) + a) / 3)))
    (hrelations : Nagata.Workers.W25.polynomialRelationIdeal (fun i => (X i).val) =
      Ideal.span ({C} : Set _))
    (chart : Fin (9 + q) → Fin 3)
    (hc : ∀ b, (X (chart b)).val
      (markedNormalBase (fun i => ((τ ^ marks i : ℝ) : ℂ))
        (logarithmicPoints (tauPower τ x0) ξ) b) ≠ 0)
    (hbase : Function.Injective (fun b => chartPoint₂ (chart b)
      (planeCoordinate (normalizedCurvePoint (fun i => (X i).val) (chart b)
        (markedNormalBase (fun i => ((τ ^ marks i : ℝ) : ℂ))
          (logarithmicPoints (tauPower τ x0) ξ) b)))))
    (hdifferential : ∀ b, polynomialGradient (Nagata.W27.directChartHom (chart b) C)
      (normalizedCurvePoint (fun i => (X i).val) (chart b)
        (markedNormalBase (fun i => ((τ ^ marks i : ℝ) : ℂ))
          (logarithmicPoints (tauPower τ x0) ξ) b)) ≠ 0) :
    ∃ F : genuineSourceSections hτ hτone marks a (d : ℤ) m, F ≠ 0 ∧
      ∀ i, HasAnalyticOrderAtLeast (𝕜 := ℂ)
        (fun x : ℂ × ℂ => localScalar F (tauPower τ x0) x.1 x.2) (ξ i, 0) m := by
  have ht : ‖(τ : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ] using hτone
  have ht0 : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hm : ∀ i, ((τ ^ marks i : ℝ) : ℂ) ≠ 0 :=
    fun i => Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hτ (marks i)).ne'
  have heq := nineThetaSection_ray_eq hτ hτone ht ht0 marks hm
  have hp : ∀ i, (nineThetaSection ht ht0 (fun i => ((τ ^ marks i : ℝ) : ℂ)) hm).val
      ((logarithmicPoints (tauPower τ x0) ξ) i).1 ≠ 0 := by
    simpa only [heq, logarithmicPoints] using hpP
  have hW := universalSupport_necessary_W_smooth_local hUniversal ht ht0
    (tauPower_ne_zero hτ (((∑ i, marks i) + a) / 3))
    (fun i => ((τ ^ marks i : ℝ) : ℂ)) hm hdisjoint
    (tauPower τ x0) (tauPower_ne_zero hτ x0) ξ hp C hC X hrelations chart hc hbase hdifferential
  change ∃ F : ActualSection (τ : ℂ)
    (tauPower τ (((∑ i, marks i) + a) / 3)) (∏ i, -((τ ^ marks i : ℝ) : ℂ))
    (d : ℤ) m (Nagata.W22.rayMarkedSection hτ hτone marks).val, F ≠ 0 ∧
    ∀ i, HasAnalyticOrderAtLeast (𝕜 := ℂ)
      (fun x : ℂ × ℂ => localScalar F (tauPower τ x0) x.1 x.2) (ξ i, 0) m at hW
  exact Eq.mp (congrArg (fun γ : ℂ =>
    ∃ F : ActualSection (τ : ℂ) (tauPower τ (((∑ i, marks i) + a) / 3)) γ
      (d : ℤ) m (Nagata.W22.rayMarkedSection hτ hτone marks).val, F ≠ 0 ∧
      ∀ i, HasAnalyticOrderAtLeast (𝕜 := ℂ)
        (fun x : ℂ × ℂ => localScalar F (tauPower τ x0) x.1 x.2) (ξ i, 0) m)
    (rayMarkedMultiplier hτ marks)) hW

end Nagata.CoefficientSpaces

end
end

section

/-! The supplied Proposition necessary-W, on the exact caller-supplied fixed
marked exponents and source multiplier. No cubic, frame, section, gradient,
normal-polynomial or quotient-existence assumption remains. -/
noncomputable section
namespace Nagata.CoefficientSpaces
open scoped BigOperators Topology
open Nagata.Workers.W12 Nagata.Workers.W10 Nagata.W20
open Nagata.Workers.W17 Nagata.Workers.W28 Nagata.ProjectiveGeometry

/-- For every fixed period, all distinct nearby moving configurations have an
actual nonzero section with the required multiplicities, with the source's
fixed marks and eta=(sum marks+a)/3 retained literally. -/
theorem source_fixed_necessary_W {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    (marks : Fin 9 → ℝ) (hmarks : Function.Injective marks)
    (hmbounds : ∀ i, 0 < marks i ∧ marks i < 1 / 2)
    (a : ℝ) (d m q : ℕ)
    (hUniversal : Nagata.W13.UniversalSupport (9 + q) d (fun _ => m)) :
    ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧
      ∀ ξ : Fin q → ℂ, Function.Injective ξ → (∀ i, ξ i ∈ U) →
        ∃ F : genuineSourceSections hτ hτone marks a (d : ℤ) m, F ≠ 0 ∧
          ∀ i, HasAnalyticOrderAtLeast (𝕜 := ℂ)
            (fun x : ℂ × ℂ => localScalar F (tauPower τ (1 / 2)) x.1 x.2) (ξ i, 0) m := by
  obtain ⟨C, _hprime, hC, X, hrelations, hcharts⟩ :=
    Nagata.W06.TorusConfiguration.exists_actual_source_smooth_geometry hτ hτone marks a
  obtain ⟨R, hR, hcfg⟩ := Nagata.W06.TorusConfiguration.exists_disk_for_fixed_period
    hτ hτone marks hmarks hmbounds
  refine ⟨Metric.ball 0 R, Metric.isOpen_ball, Metric.mem_ball_self hR, ?_⟩
  intro ξ hξ hξU
  have hnorm : ∀ i, ‖ξ i‖ < R := by
    intro i
    simpa only [Metric.mem_ball, dist_zero_right] using hξU i
  obtain ⟨hinj,hPi⟩ := hcfg q ξ hξ hnorm
  obtain ⟨chart,hc,hbase,hdifferential⟩ := hcharts q ξ hinj
  apply source_necessary_W_of_smooth_cubic_geometry hτ hτone hUniversal marks a (1 / 2)
    (source_marked_orbits_disjoint hτ hτone marks hmarks hmbounds) ξ ?_
    C hC X hrelations chart hc hbase hdifferential
  intro i
  rw [source_markedPi_cover_eq]
  exact hPi i

end Nagata.CoefficientSpaces

end
end

section

/-! Exact scaled/reindexed construction interface for the full target assembly.
Every original fixed marked exponent and source a is preserved. Neither a basis
nor any geometric existence premise appears. -/
noncomputable section
namespace Nagata.CoefficientSpaces
open Filter Topology
open Nagata.Workers.W12 Nagata.Workers.W10 Nagata.W20 Nagata.Workers.W28

/-- Scaling the actual universal plane equations gives the source construction
for the same fixed marks at every period, hence on the required punctured limit. -/
theorem source_fixed_scaled_construction {r d m : ℕ} (hr : 9 ≤ r)
    (hUniversal : Nagata.W13.UniversalSupport r d (fun _ => m))
    (n : ℕ) (marks : Fin 9 → ℝ) (hmarks : Function.Injective marks)
    (hmbounds : ∀ i, 0 < marks i ∧ marks i < 1 / 2) (a : ℝ) :
    ∀ᶠ τ : ℝ in 𝓝[>] (0 : ℝ),
      ∃ (hτ : 0 < τ) (hτone : τ < 1) (U : Set ℂ),
        IsOpen U ∧ (0 : ℂ) ∈ U ∧
        ∀ ξ : Fin (r - 9) → ℂ, Function.Injective ξ → (∀ i, ξ i ∈ U) →
          ∃ F : genuineSourceSections hτ hτone marks a ((n * d : ℕ) : ℤ) (n * m),
            F ≠ 0 ∧ ∀ i, HasAnalyticOrderAtLeast (𝕜 := ℂ)
              (fun x : ℂ × ℂ => localScalar F (tauPower τ (1 / 2)) x.1 x.2)
              (ξ i, 0) (n * m) := by
  have hrEq : r = 9 + (r - 9) := by omega
  have hscaled : Nagata.W13.UniversalSupport (9 + (r - 9)) (n * d) (fun _ => n * m) := by
    have hu : Nagata.W13.UniversalSupport r (n * d) (fun _ => n * m) := by
      simpa only [Nat.mul_comm] using Nagata.W13.universalSupport_pow hUniversal n
    exact Eq.mp (congrArg (fun R : ℕ =>
      Nagata.W13.UniversalSupport R (n * d) (fun _ => n * m)) hrEq) hu
  have hone : ∀ᶠ τ : ℝ in 𝓝[>] (0 : ℝ), τ < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [self_mem_nhdsWithin, hone] with τ hτ hτone
  obtain ⟨U,hU,h0,hEvery⟩ := source_fixed_necessary_W hτ hτone marks hmarks hmbounds
    a (n * d) (n * m) (r - 9) hscaled
  exact ⟨hτ,hτone,U,hU,h0,hEvery⟩

end Nagata.CoefficientSpaces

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

/-!
# Full Nagata theorem: final source assembly
-/
noncomputable section
namespace Nagata.W13

/-- The unchanged full coordinate statement, for every square and nonsquare
`r≥10`, all positive degrees, and all nonnegative unequal multiplicity vectors.
No geometric construction or universal-exclusion premise remains. -/
theorem nagata_full : Nagata.FullNagata := by
  apply fullNagata_of_genuine_source_construction
  intro r hr _hns d m _hd _hm _hlow _hupp hU
    n _delta x _hn _hdelta _hdeltahalf hxinj hxbounds _hxsum
    _hfirst _hsecond _hnonempty
  exact CoefficientSpaces.source_fixed_scaled_construction
    (le_trans (by decide : 9 ≤ 10) hr) hU n x hxinj hxbounds
    (3 * (Real.sqrt r - 3))

end Nagata.W13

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

theorem nagata_conjecture_coordinates_oai : FullNagata := W13.nagata_full


end Nagata

end
end

end OAI
end

theorem solution : type_of% @OAI.Nagata.nagata_conjecture_coordinates_oai := @OAI.Nagata.nagata_conjecture_coordinates_oai
