-- Prove2me | solution 1 for OAI.Analysis.PDE.Elliptic.exists_inverse_chart_fourth_holder
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T13:59:46.693155+00:00
-- url     : https://prove2.me/submissions/86f6a079-b0d4-4662-afa2-5f6e738fd5eb

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.BoxIntegral.Box.SubboxInduction
import Mathlib.Analysis.BoxIntegral.Partition.Measure
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.UniformSpace.CompleteSeparated
import Mathlib.Topology.UnitInterval
import Definitions.hex_a6.hex_06.Def_OAIQ538LSB006
import Theorems.hex_ef.hex_9c.Thm_OAI_Analysis_PDE_Elliptic_exists_fourth_holder_of_chart_jets

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_SmoothJetBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter Module Metric
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A C¹ map has a finite Hölder bound of every exponent at most one on
each compact set, without assuming the compact set is convex. -/
theorem smooth_jet_compact_holder_bound
    (f : E → F) (hf : ContDiff ℝ 1 f) {K : Set E} (hK : IsCompact K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ (∀ x ∈ K, ‖f x‖ ≤ C) ∧
      ∀ x ∈ K, ∀ y ∈ K, ‖f x-f y‖ ≤ C*dist x y^α := by
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  have hsub : K ⊆ closedBall (0 : E) R := by
    intro x hx
    simpa only [mem_closedBall,dist_zero_right,id_eq] using hR x hx
  obtain ⟨L,hL⟩ := hf.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0 : E) R) (isCompact_closedBall (0 : E) R)
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
  let U := max M 0
  have hU : 0 ≤ U := le_max_right _ _
  have hU' x (hx : x ∈ K) : ‖f x‖ ≤ U := (hM x hx).trans (le_max_left _ _)
  refine ⟨(L : ℝ)+2*U+1,by positivity,?_,?_⟩
  · intro x hx
    exact (hU' x hx).trans (by nlinarith [L.coe_nonneg])
  · intro x hx y hy
    by_cases hd : dist x y ≤ 1
    · have hp := Real.self_le_rpow_of_le_one dist_nonneg hd hα1
      have hxy : ‖f x-f y‖ ≤ (L : ℝ)*dist x y := by
        simpa only [dist_eq_norm] using hL.dist_le_mul x (hsub hx) y (hsub hy)
      exact hxy.trans ((mul_le_mul_of_nonneg_left hp L.coe_nonneg).trans
        (mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg dist_nonneg α)))
    · have hp : 1 ≤ dist x y^α := Real.one_le_rpow (le_of_not_ge hd) hα
      have hb : ‖f x-f y‖ ≤ 2*U := (norm_sub_le _ _).trans (by linarith [hU' x hx,hU' y hy])
      calc
        _ ≤ 2*U := hb
        _ ≤ 2*U*(dist x y)^α := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [L.coe_nonneg]) (Real.rpow_nonneg dist_nonneg α)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Boundary_LowerJetHolder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Actual local derivative bounds as Hölder fields. -/

noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] in
theorem exists_holder_field_of_bounds {S : Set E} {α M : ℝ}
    (hα : 0 ≤ α) (hM : 0 ≤ M) (f : E → F) (hf : ContinuousOn f S)
    (hn : ∀ x ∈ S, ‖f x‖ ≤ M)
    (hh : ∀ x ∈ S, ∀ y ∈ S, ‖f x-f y‖ ≤ M*‖x-y‖^α) :
    ∃ P : HolderMap S F α, (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value P x = f x) ∧ ‖P‖ ≤ M := by
  let b : S →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => f x) hf.domRestrict M (fun x => hn x x.property)
  have hb (x y : S) : ‖b x-b y‖ ≤ M*dist x y^α := by
    change ‖f x-f y‖ ≤ M*dist x y^α
    simpa only [Subtype.dist_eq, dist_eq_norm] using hh x x.property y y.property
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα b hb, fun _ => rfl, ?_⟩
  exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα b hM hb).trans
    (max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hM _) le_rfl)

theorem exists_fixed_holder_on_compact [ProperSpace E] {S : Set E}
    (hS : IsCompact S) (f : E → F) (hf : ContDiff ℝ 1 f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ P : HolderMap S F α, ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value P x = f x := by
  obtain ⟨C, hC, hn, hh⟩ := OAI.Analysis.PDE.Dirichlet.smooth_jet_compact_holder_bound f hf hS hα hα1
  obtain ⟨P, hP, _⟩ := exists_holder_field_of_bounds hα hC.le f hf.continuous.continuousOn hn
    (fun x hx y hy => by simpa only [dist_eq_norm] using hh x hx y hy)
  exact ⟨P, hP⟩

end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Fourth_ChartJets
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.fieldEvaluation_apply _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.holderAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderLinearAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthFixed1Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthFixed1Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthFixed2Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthFixed2Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthFixed3Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthFixed3Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthFixed4Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthFixed4Space
/-- The fixed smooth coordinate map supplies all four Hölder coefficient
fields on an arbitrary compact patch, with no convexity requirement. -/
theorem exists_fixed_compact_fourth_chart_jets {S : Set E} (hS : IsCompact S)
    {P : E → E} (hP : ContDiff ℝ 5 P) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ (J : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E) α)
      (K : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E) α)
      (L : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
      (V : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α),
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J x = fderiv ℝ P x) ∧
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value K x = fderiv ℝ (fderiv ℝ P) x) ∧
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value L x = fderiv ℝ (fderiv ℝ (fderiv ℝ P)) x) ∧
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ P))) x) := by
  have h₁ : ContDiff ℝ 4 (fderiv ℝ P) := hP.fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 3 (fderiv ℝ (fderiv ℝ P)) := h₁.fderiv_right (by norm_num)
  have h₃ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ (fderiv ℝ P))) := h₂.fderiv_right (by norm_num)
  have h₄ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ P)))) := h₃.fderiv_right (by norm_num)
  obtain ⟨J,hJ⟩ := OAI.Analysis.Normed.Function.Holder.exists_fixed_holder_on_compact hS _ (h₁.of_le (by norm_num)) hα hα1
  obtain ⟨K,hK⟩ := OAI.Analysis.Normed.Function.Holder.exists_fixed_holder_on_compact hS _ (h₂.of_le (by norm_num)) hα hα1
  obtain ⟨L,hL⟩ := OAI.Analysis.Normed.Function.Holder.exists_fixed_holder_on_compact hS _ (h₃.of_le (by norm_num)) hα hα1
  obtain ⟨V,hV⟩ := OAI.Analysis.Normed.Function.Holder.exists_fixed_holder_on_compact hS _ h₄ hα hα1
  exact ⟨J,K,L,V,hJ,hK,hL,hV⟩

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Fourth_ChartBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthBound1Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthBound1Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthBound2Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthBound2Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthBound3Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthBound3Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthBound4Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthBound4Space
theorem exists_bounded_fourth_chart_jets {S : Set E} (hS : IsCompact S)
    {P : E → E} (hP : ContDiff ℝ 5 P) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ (J : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E) α)
      (K : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E) α)
      (L : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
      (V : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α),
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J x = fderiv ℝ P x) ∧
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value K x = fderiv ℝ (fderiv ℝ P) x) ∧
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value L x = fderiv ℝ (fderiv ℝ (fderiv ℝ P)) x) ∧
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ P))) x) ∧
      ‖J‖ ≤ A ∧ ‖K‖ ≤ A ∧ ‖L‖ ≤ A ∧ ‖V‖ ≤ A := by
  obtain ⟨J,K,L,V,hJ,hK,hL,hV⟩ := exists_fixed_compact_fourth_chart_jets hS hP hα hα1
  let A := 1+‖J‖+‖K‖+‖L‖+‖V‖
  have hA : 1 ≤ A := by dsimp only [A] <;> linarith [norm_nonneg J,norm_nonneg K,norm_nonneg L,norm_nonneg V]
  refine ⟨A,hA,J,K,L,V,hJ,hK,hL,hV,?_,?_,?_,?_⟩
  · dsimp only [A] <;> linarith [norm_nonneg K,norm_nonneg L,norm_nonneg V]
  · dsimp only [A] <;> linarith [norm_nonneg J,norm_nonneg L,norm_nonneg V]
  · dsimp only [A] <;> linarith [norm_nonneg J,norm_nonneg K,norm_nonneg V]
  · dsimp only [A] <;> linarith [norm_nonneg J,norm_nonneg K,norm_nonneg L]

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Fourth_Tensor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.Normed.Function.Holder

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]

attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthTensorFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthTensorFirstSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthTensorSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthTensorSecondSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthTensorThirdGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthTensorThirdSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthTensorFourthGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthTensorFourthSpace
theorem HasFourthHolderBound.mono {S : Set E} {α : ℝ} {u : E → ℝ} {M N : ℝ}
    (h : HasFourthHolderBound S α u M) (hMN : M ≤ N) : HasFourthHolderBound S α u N := by
  obtain ⟨Q,hQ,hQn⟩ := h
  exact ⟨Q,hQ,hQn.trans hMN⟩

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_InverseFourthHolder
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I

attribute [local instance] OAI.Analysis.PDE.Elliptic.inverseFourthScalar1Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.inverseFourthScalar1Space
local instance inverseFourthScalar2Group_refa1e0_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Elliptic.inverseFourthScalar2Space
local instance inverseFourthScalar3Group_refa1e0_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance inverseFourthScalar3Space_refa1e0_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance inverseFourthScalar4Group_refa1e0_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance inverseFourthScalar4Space_refa1e0_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance inverseFourthMap1Group_refa1e0_1 : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance inverseFourthMap1Space_refa1e0_1 : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance inverseFourthMap2Group_refa1e0_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance inverseFourthMap2Space_refa1e0_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance inverseFourthMap3Group_refa1e0_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance inverseFourthMap3Space_refa1e0_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance inverseFourthMap4Group_refa1e0_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance inverseFourthMap4Space_refa1e0_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
omit [DecidableEq I] in
/-- Return the full fourth derivative from a fixed smooth chart. The
constant is chosen before the solution, and depends linearly on its lower
jet and fourth-derivative bounds. -/
theorem exists_inverse_chart_fourth_holder_oai {S : Set E} (hS : IsCompact S)
    {P : E → E} (hP : ContDiff ℝ 5 P) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ K : Set E, MapsTo P S K → ∀ v u : E → ℝ, ContDiff ℝ 4 v →
      (∀ x ∈ S, (fun y => v (P y)) =ᶠ[𝓝 x] u) →
      ∀ N M : ℝ, 0 ≤ N → 0 ≤ M → OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn v K α N →
      (∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x‖ ≤ N) →
      (∀ x ∈ K, ∀ y ∈ K,
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ v)) y‖ ≤
          N*‖x-y‖^α) →
      HasFourthHolderBound K α v M → HasFourthHolderBound S α u (C*(N+M)) := by
  obtain ⟨A,hA,J,J₂,J₃,J₄,hJ,hJ₂,hJ₃,hJ₄,hJn,hJ₂n,hJ₃n,hJ₄n⟩ :=
    exists_bounded_fourth_chart_jets hS hP hα hα1
  obtain ⟨L,hL,_,hLip⟩ := OAI.Analysis.PDE.Dirichlet.smooth_jet_compact_holder_bound P (hP.of_le (by norm_num))
    hS (by norm_num : (0 : ℝ) ≤ 1) le_rfl
  let B := max 1 (L^α)
  have hB : 0 ≤ B := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  let C := (Fintype.card I : ℝ)^4*15*(2*A)^4*B+1
  refine ⟨C,by dsimp only [C] <;> positivity,?_⟩
  intro K hPK v u hv heq N M hN hM hvb hvn hvh hvfour
  have hpl (x y : S) : dist (P x) (P y) ≤ L*dist x y := by
    simpa only [Subtype.dist_eq,dist_eq_norm,Real.rpow_one] using hLip x x.property y y.property
  have hc := exists_fourth_holder_of_chart_jets hα hA hL.le (hP.of_le (by norm_num))
    hPK hpl J J₂ J₃ J₄ hJ hJ₂ hJ₃ hJ₄
    hJn hJ₂n hJ₃n hJ₄n
    v hv hN hM hvb hvn hvh hvfour
  have hc' : HasFourthHolderBound S α (fun y => v (P y)) (C*(N+M)) := hc.mono (by
    calc
      _ = (C-1)*(N+M) := by dsimp only [C] <;> ring
      _ ≤ C*(N+M) := mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hN hM))
  obtain ⟨U,hU,hUn⟩ := hc'
  refine ⟨U,?_,hUn⟩
  intro x
  exact (hU x).trans ((((heq x x.property).fderiv.fderiv).fderiv).fderiv_eq)

end OAI.Analysis.PDE.Elliptic
end
end

theorem solution.{u_1} : type_of% @OAI.Analysis.PDE.Elliptic.exists_inverse_chart_fourth_holder_oai.{u_1} := @OAI.Analysis.PDE.Elliptic.exists_inverse_chart_fourth_holder_oai.{u_1}
