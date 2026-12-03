-- Prove2me | solution 1 for OAI.LinearAlgebra.SpectralBooks.exists_book_prices_of_doubled_cubes_q682
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T19:59:47.707822+00:00
-- url     : https://prove2.me/submissions/db63034e-785e-42b9-b984-b7fa8d0dfd52

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Algebra.IsSimpleRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Countable
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Star
import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Sum
import Mathlib.MeasureTheory.Category.MeasCat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.BoundedContinuousFunction
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.ProductMeasure
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.Tactic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.UniformSpace.Uniformizable
import Definitions.hex_af.hex_00.Def_OAIQ552S000
import Definitions.hex_2f.hex_2e.Def_OAIQ682SF000
import Definitions.hex_38.hex_ea.Def_OAIQ682EF002

section
-- module Solutions.OAIQ682EF.Compat
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
/-- d13f23b's `ProbabilityTheory.charFun_map_eq_charFun_map_inner_one` (InvariantIsing CavityPrecisionTiltLaw, q251). -/
theorem _root_.ProbabilityTheory.charFun_map_eq_charFun_map_inner_one {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : MeasureTheory.Measure Ω} {Y : Ω → E} (hY : AEMeasurable Y μ) (t : E) :
    MeasureTheory.charFun (μ.map Y) t = MeasureTheory.charFun (μ.map fun ω => inner ℝ (Y ω) t) 1 := by
  have h2 : AEMeasurable (fun ω => inner ℝ (Y ω) t) μ := by fun_prop
  rw [MeasureTheory.charFun_apply, MeasureTheory.charFun_apply_real,
    MeasureTheory.integral_map hY (by fun_prop), MeasureTheory.integral_map h2 (by fun_prop)]
  simp
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ682EF.AffineBernstein_SphereIsometry
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Set MeasureTheory
open scoped BigOperators ContDiff ENNReal
namespace AffineBernstein
open intervalIntegral
open scoped Pointwise

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma linearIsometrySphere_cone_preimage (f : E ≃ₗᵢ[ℝ] F)
    (s : Set (Metric.sphere (0:F) 1)) :
    f ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' s)) =
      Ioo (0:ℝ) 1 • (Subtype.val '' ((linearIsometrySphereHomeomorph f) ⁻¹' s)) := by
  ext x
  constructor
  · rintro ⟨t,ht,y,⟨e,he,rfl⟩,h⟩
    let d : Metric.sphere (0:E) 1 := ⟨f.symm e,by
      simp⟩
    refine ⟨t,ht,d,⟨d,?_,rfl⟩,?_⟩
    · change linearIsometrySphereHomeomorph f d ∈ s
      have hd : linearIsometrySphereHomeomorph f d = e := by ext; simp [d]
      rwa [hd]
    · apply f.injective
      simpa [d] using h
  · rintro ⟨t,ht,y,⟨e,he,rfl⟩,h⟩
    refine ⟨t,ht,f e,⟨linearIsometrySphereHomeomorph f e,he,rfl⟩,?_⟩
    rw [← h,map_smul]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

/- The Haar-induced sphere measure is preserved by every linear isometry.
No surface-measure normalization or Jacobian identity is assumed. -/
theorem linearIsometrySphere_measurePreserving (f : E ≃ₗᵢ[ℝ] F) :
    MeasurePreserving (linearIsometrySphereHomeomorph f)
      (volume : Measure E).toSphere (volume : Measure F).toSphere := by
  refine ⟨(linearIsometrySphereHomeomorph f).measurable,?_⟩
  ext s hs
  rw [Measure.map_apply (linearIsometrySphereHomeomorph f).measurable hs,
    Measure.toSphere_apply' _ ((linearIsometrySphereHomeomorph f).measurable hs),
    Measure.toSphere_apply' _ hs,← linearIsometrySphere_cone_preimage]
  have hp (t : Set F) : volume (f ⁻¹' t) = volume t := by
    calc
      volume (f ⁻¹' t) = (Measure.map f volume) t :=
        (f.toHomeomorph.measurableEmbedding.map_apply volume t).symm
      _ = volume t := congrArg (fun μ : Measure F => μ t) f.measurePreserving.map_eq
  rw [hp,f.toLinearEquiv.finrank_eq]

end AffineBernstein
end

end OAI
end

section
-- module Solutions.OAIQ682EF.HyperbolicGroups_CATZero
attribute [-instance] _root_.OAI.HyperbolicObstruction.TangentRay.instPseudoMetricSpace _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section
noncomputable section
open scoped Topology ContinuousMap

noncomputable section
namespace HyperbolicObstruction
namespace CATZero

variable {X : Type*} [MetricSpace X]

theorem cn_of_dist (h : CATZero X) {x y p : X} (z : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hx : dist x p = t * dist x y)
    (hy : dist p y = (1 - t) * dist x y) :
    dist z p ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 -
      t * (1 - t) * dist x y ^ 2 := by
  rw [eq_segment_of_dist h ht hx hy]
  exact segment_cn h x y z ht

end CATZero
end HyperbolicObstruction

end
end
end
end

end OAI
end

section
-- module Solutions.OAIQ682EF.HyperbolicGroups_MetricHexagon
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section
noncomputable section
open scoped Topology ContinuousMap
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section


noncomputable section


noncomputable section

noncomputable section


noncomputable section
open scoped BigOperators ENNReal
namespace HyperbolicObstruction
namespace MetricScale
universe u

variable {r : ℝ} {hr : 0 < r} {X : Type u} [MetricSpace X]

variable (h : CATZero X)
include h

lemma val_segment (x y : Space r hr X) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (CATZero.segment (catZero h) x y t).val = CATZero.segment h x.val y.val t := by
  let z : Space r hr X := ⟨CATZero.segment h x.val y.val t⟩
  have he : z = CATZero.segment (catZero h) x y t := by
    apply CATZero.eq_segment_of_dist (catZero h) ht
    · change r * dist x.val (CATZero.segment h x.val y.val t) = t * (r * dist x.val y.val)
      rw [CATZero.segment_left h _ _ ht]
      ring
    · change r * dist (CATZero.segment h x.val y.val t) y.val = (1 - t) * (r * dist x.val y.val)
      rw [CATZero.segment_right h _ _ ht]
      ring
  exact congrArg Space.val he.symm

end MetricScale


end HyperbolicObstruction
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end

end OAI
end

section
-- module Solutions.OAIQ682EF.HyperbolicGroups_MetricProduct
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section
noncomputable section
open scoped Topology ContinuousMap
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open scoped BigOperators ENNReal

noncomputable section


noncomputable section
open Filter Topology
namespace HyperbolicObstruction
namespace MetricLimit
universe u
variable (U : Ultrafilter ℕ) (X : ℕ → Type u) [∀ n, MetricSpace (X n)] (o : ∀ n, X n)

variable {U X o}

variable (h : ∀ n, CATZero (X n))

include h

/-- Uniqueness identifies actual chosen limit segments, not just their endpoints. -/
lemma point_segment (x y : Bounded U X o) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    point (segment h x y t) = CATZero.segment (catZero h) (point x) (point y) t := by
  apply CATZero.eq_segment_of_dist (catZero h) ht
  · have he := segment_dist h x y (s := 0) (by norm_num) ht
    rw [segment_zero, zero_sub, abs_neg, abs_of_nonneg ht.1] at he
    exact he
  · have he := segment_dist h x y ht (t := 1) (by norm_num)
    rw [segment_one, abs_of_nonpos (sub_nonpos.mpr ht.2)] at he
    simpa only [neg_sub] using he

end MetricLimit
end HyperbolicObstruction

end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end

end OAI
end

section
-- module Solutions.OAIQ682EF.Perceptron_Pressure_FiniteTerminal
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators BoundedContinuousFunction
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace
open scoped Pointwise
namespace SphericalPerceptronFreeEnergy
open Matrix
open scoped RealInnerProductSpace MatrixOrder
open TopologicalSpace
open scoped Polynomial

open scoped ContDiff

lemma radialNormalizer_pos (n : ℕ) : 0 < radialNormalizer n := by
  unfold radialNormalizer
  positivity

lemma canonicalRadialDensity_pos (n : ℕ) (b : ℝ) (x : RadialSpace n) :
    0 < canonicalRadialDensity n b x := mul_pos (radialNormalizer_pos n) (Real.exp_pos _)

lemma canonicalRadialDensity_continuous (n : ℕ) (b : ℝ) :
    Continuous (canonicalRadialDensity n b) := by unfold canonicalRadialDensity; fun_prop

lemma integrable_exp_neg_norm_sq (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : RadialSpace n => Real.exp (-(b/2)*‖x‖^2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := ((b/2 : ℝ) : ℂ)) (by simpa using half_pos hb) 0 (0 : RadialSpace n)).re
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  ext x
  simp only [zero_mul,add_zero,← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_neg,
    ]
  exact (Complex.exp_ofReal_re _).symm

lemma canonicalRadialDensity_integrable (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (canonicalRadialDensity n b) :=
  (integrable_exp_neg_norm_sq n hb).const_mul _

lemma canonicalRadialDensity_integral (n : ℕ) {b : ℝ} (hb : 0 < b) :
    (∫ x, canonicalRadialDensity n b x) = b ^ (-((n+1 : ℕ) : ℝ)/2) := by
  simp only [canonicalRadialDensity]
  rw [integral_const_mul,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (half_pos hb)]
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  rw [show Real.pi/(b/2) = (2*Real.pi)/b by ring,Real.div_rpow (by positivity) hb.le]
  unfold radialNormalizer
  rw [show -((n+1 : ℕ) : ℝ)/2 = -(((n+1 : ℕ) : ℝ)/2) by ring, Real.rpow_neg hb.le]
  field_simp

instance instIsProbabilityMeasureRadialSpaceCanonicalRadialMassOfNatReal (n : ℕ) : IsProbabilityMeasure (canonicalRadialMass n 1) := by
  constructor
  rw [canonicalRadialMass,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,← ofReal_integral_eq_lintegral_ofReal
      (canonicalRadialDensity_integrable n (by norm_num : (0:ℝ)<1))
      (Eventually.of_forall fun x => (canonicalRadialDensity_pos n 1 x).le),
    canonicalRadialDensity_integral n (by norm_num : (0:ℝ)<1)]
  simp

end SphericalPerceptronFreeEnergy

end

end OAI
end

section
-- module Solutions.OAIQ682EF.Perceptron_Variational_NormSquareBand
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators BoundedContinuousFunction
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace
open scoped Pointwise
namespace SphericalPerceptronFreeEnergy
open Matrix
open scoped RealInnerProductSpace MatrixOrder
open TopologicalSpace
open scoped Polynomial
open scoped ContDiff

section Polar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

lemma polar_lintegral (f : E → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂μ) =
      ∫⁻ u : Metric.sphere (0:E) 1, ∫⁻ r : Ioi (0:ℝ),
        f ((r:ℝ) • (u:E)) ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1) ∂μ.toSphere := by
  let h := homeomorphUnitSphereProd E
  let F : Metric.sphere (0:E) 1 × Ioi (0:ℝ) → ℝ≥0∞ :=
    fun p => f ((p.2:ℝ) • (p.1:E))
  have hF : Measurable F := hf.comp (measurable_snd.subtype_val.smul measurable_fst.subtype_val)
  calc
    _ = ∫⁻ x : ({(0:E)}ᶜ : Set E), f (x:E) ∂μ.comap Subtype.val := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl,
        restrict_compl_singleton]
    _ = ∫⁻ p, F p ∂μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1)) := by
      convert (μ.measurePreserving_homeomorphUnitSphereProd.lintegral_comp hF) using 1
      all_goals try with_reducible_and_instances rfl
      apply lintegral_congr
      intro x
      change f (x:E) = f ((h x).2.val • (h x).1.val)
      have he := congrArg Subtype.val (h.symm_apply_apply x)
      exact congrArg f he.symm
    _ = _ := lintegral_prod _ hF.aemeasurable

lemma polar_lintegral_swap (f : E → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂μ) =
      ∫⁻ r : Ioi (0:ℝ), ∫⁻ u : Metric.sphere (0:E) 1,
        f ((r:ℝ) • (u:E)) ∂μ.toSphere ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1) := by
  rw [polar_lintegral μ f hf]
  exact lintegral_lintegral_swap
    (hf.comp (measurable_snd.subtype_val.smul measurable_fst.subtype_val)).aemeasurable

lemma angular_total_ne_zero : μ.toSphere univ ≠ 0 := by
  exact Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero μ)

lemma polar_lintegral_normalized (f : E → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂μ) =
      ∫⁻ r : Ioi (0:ℝ), ∫⁻ u : Metric.sphere (0:E) 1,
        f ((r:ℝ) • (u:E)) ∂normalizedAngular μ ∂haarRadiusMeasure μ := by
  rw [haarRadiusMeasure,lintegral_smul_measure]
  simp only [normalizedAngular,lintegral_smul_measure,smul_eq_mul]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (angular_total_ne_zero μ)),← mul_assoc,
    ENNReal.mul_inv_cancel (angular_total_ne_zero μ) (measure_ne_top _ _),one_mul]
  exact polar_lintegral_swap μ f hf

lemma polar_weighted_lintegral (f : E → ℝ≥0∞) (hf : Measurable f)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x, g ‖x‖ * f x ∂μ) =
      ∫⁻ r : Ioi (0:ℝ), g r * (∫⁻ u : Metric.sphere (0:E) 1,
        f ((r:ℝ) • (u:E)) ∂normalizedAngular μ) ∂haarRadiusMeasure μ := by
  rw [polar_lintegral_normalized μ (fun x => g ‖x‖ * f x) ((hg.comp measurable_norm).mul hf)]
  apply lintegral_congr
  intro r
  have hnorm (u : Metric.sphere (0:E) 1) : ‖(r:ℝ) • (u:E)‖ = (r:ℝ) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos r.property]; simp
  simp only [hnorm]
  exact lintegral_const_mul _ ((hf.comp (measurable_subtype_coe.const_smul (r:ℝ))))

end Polar

end SphericalPerceptronFreeEnergy

end

end OAI
end

section
-- module Solutions.OAIQ682EF.Perceptron_Sphere_SphereBridge
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators BoundedContinuousFunction

namespace SphericalPerceptronFreeEnergy

lemma canonicalRadialDensity_complete_square (n : ℕ) {b : ℝ} (hb : 0 < b)
    (z x : Spin (n+1)) :
    canonicalRadialDensity n b x * Real.exp (inner ℝ z x) =
      Real.exp (‖z‖^2/(2*b)) * canonicalRadialDensity n b (x - b⁻¹ • z) := by
  have he : -(b/2)*‖x‖^2 + inner ℝ z x = ‖z‖^2/(2*b) - (b/2)*‖x-b⁻¹ • z‖^2 := by
    rw [norm_sub_sq_real,inner_smul_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hb),mul_pow,real_inner_comm x z]
    field_simp
    ring
  unfold canonicalRadialDensity
  calc
    _ = radialNormalizer n * Real.exp (-(b/2)*‖x‖^2 + inner ℝ z x) := by rw [Real.exp_add]; ring
    _ = _ := by rw [he,Real.exp_sub,neg_mul,Real.exp_neg]; ring

lemma canonicalRadial_linear_integral (n : ℕ) {b : ℝ} (hb : 0 < b)
    (z : Spin (n+1)) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (inner ℝ z x)) ∂canonicalRadialMass n b) =
      ENNReal.ofReal (Real.exp (-((n+1:ℕ):ℝ)*Real.log b/2 + ‖z‖^2/(2*b))) := by
  rw [canonicalRadialMass,lintegral_withDensity_eq_lintegral_mul _
    (canonicalRadialDensity_continuous n b).measurable.ennreal_ofReal (by fun_prop)]
  simp only [Pi.mul_apply,← ENNReal.ofReal_mul (canonicalRadialDensity_pos n b _).le,
    canonicalRadialDensity_complete_square n hb]
  simp_rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (canonicalRadialDensity n b x)) (b⁻¹ • z)]
  rw [← ofReal_integral_eq_lintegral_ofReal (canonicalRadialDensity_integrable n hb)
    (Eventually.of_forall fun x => (canonicalRadialDensity_pos n b x).le),
    canonicalRadialDensity_integral n hb,← ENNReal.ofReal_mul (Real.exp_pos _).le,
    Real.rpow_def_of_pos hb,← Real.exp_add]
  congr 2
  ring

end SphericalPerceptronFreeEnergy
end

end OAI
end

section
-- module Solutions.OAIQ682EF.Perceptron_Sphere_SphereHeat
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal
namespace SphericalPerceptronFreeEnergy

lemma integral_exp_inner_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (v : E) (a : ℝ) : (∫ x, Real.exp (a*inner ℝ v x) ∂stdGaussian E)=
      Real.exp (a^2*‖v‖^2/2) := by
  have H := mgf_gaussianReal
    (IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) (innerSL ℝ v)) a
  simp only [integral_strongDual_stdGaussian,variance_dual_stdGaussian,innerSL_apply_norm,Real.coe_toNNReal (‖v‖^2) (sq_nonneg ‖v‖),zero_mul,zero_add] at H
  change (∫ x, Real.exp (a*inner ℝ v x) ∂stdGaussian E)=Real.exp (‖v‖^2*a^2/2) at H
  convert H using 1
  all_goals try with_reducible_and_instances rfl
  congr 1
  ring

end SphericalPerceptronFreeEnergy
end

end OAI
end

section
-- module Solutions.OAIQ682EF.Perceptron_Sphere_GaussianPolar
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
namespace SphericalPerceptronFreeEnergy

lemma canonicalRadial_exp_integrable (n : ℕ) (z : Spin (n+1)) :
    Integrable (fun x => Real.exp (inner ℝ z x)) (canonicalRadialMass n 1) := by
  apply (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
    (Eventually.of_forall fun x => (Real.exp_pos _).le)).mp
  rw [canonicalRadial_linear_integral n (by norm_num)]
  exact ENNReal.ofReal_ne_top

lemma canonicalRadial_exp_integral (n : ℕ) (z : Spin (n+1)) :
    (∫ x, Real.exp (inner ℝ z x) ∂canonicalRadialMass n 1)=Real.exp (‖z‖^2/2) := by
  have h := canonicalRadial_linear_integral n (b:=1) (by norm_num) z
  rw [←ofReal_integral_eq_lintegral_ofReal (canonicalRadial_exp_integrable n z)
    (Eventually.of_forall fun x => (Real.exp_pos _).le)] at h
  apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x => (Real.exp_pos _).le) (Real.exp_pos _).le).mp
  simpa using h

lemma canonicalRadialMass_eq_stdGaussian (n : ℕ) :
    canonicalRadialMass n 1=stdGaussian (Spin (n+1)) := by
  apply Measure.ext_of_charFun
  funext z
  have hm : mgf (fun x => inner ℝ z x) (canonicalRadialMass n 1)=
      mgf (fun x => inner ℝ z x) (stdGaussian (Spin (n+1))) := by
    funext t
    change (∫ x, Real.exp (t*inner ℝ z x) ∂canonicalRadialMass n 1)=
      (∫ x, Real.exp (t*inner ℝ z x) ∂stdGaussian (Spin (n+1)))
    rw [integral_exp_inner_stdGaussian]
    have h := canonicalRadial_exp_integral n (t • z)
    simp only [real_inner_smul_left,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h
    exact h
  have hs : integrableExpSet (fun x => inner ℝ z x) (canonicalRadialMass n 1)=univ := by
    apply eq_univ_of_forall
    intro t
    change Integrable (fun x => Real.exp (t*inner ℝ z x)) _
    simpa only [real_inner_smul_left] using canonicalRadial_exp_integrable n (t • z)
  have h := eqOn_complexMGF_of_mgf hm (show (Complex.I:ℂ)∈{w | w.re∈interior
    (integrableExpSet (fun x => inner ℝ z x) (canonicalRadialMass n 1))} by simp [hs])
  simpa only [complexMGF,charFun_apply,real_inner_comm z, mul_comm Complex.I] using h

lemma stdGaussian_polar_lintegral (n : ℕ) (f : Spin (n+1) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂stdGaussian (Spin (n+1)))=
      ∫⁻ r : Ioi (0:ℝ), ∫⁻ u : Metric.sphere (0:Spin (n+1)) 1,
        f (r.val • u.val) ∂unitSphereLaw (n+1) ∂gaussianRadiusLaw n := by
  rw [←canonicalRadialMass_eq_stdGaussian,canonicalRadialMass,
    lintegral_withDensity_eq_lintegral_mul _
      (canonicalRadialDensity_continuous n 1).measurable.ennreal_ofReal hf]
  change (∫⁻ x, gaussianRadialWeight n ‖x‖ * f x)=_
  rw [polar_weighted_lintegral volume f hf (gaussianRadialWeight n) (by unfold gaussianRadialWeight; fun_prop)]
  rw [gaussianRadiusLaw,lintegral_withDensity_eq_lintegral_mul _ (by unfold gaussianRadialWeight; fun_prop)]
  · rfl
  · exact Measurable.lintegral_prod_right (hf.comp (measurable_fst.subtype_val.smul measurable_snd.subtype_val))

instance gaussianRadiusLaw_probability (n : ℕ) : IsProbabilityMeasure (gaussianRadiusLaw n) := by
  constructor
  have h := stdGaussian_polar_lintegral n (fun _ => 1) measurable_const
  simpa using h.symm

end SphericalPerceptronFreeEnergy
end

end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_AffinePatch
attribute [-instance] _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Centering a Euclidean patch in its affine span -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A nonempty convex patch admits affine Euclidean coordinates centered at a
relative interior point. This also applies to a singleton in its zero-dimensional span. -/
theorem exists_centered_affinePatch {C : Set E} (hC : Convex ℝ C) (hne : C.Nonempty) :
    ∃ i : (affineSpan ℝ C).direction →ᵃⁱ[ℝ] E,
      C ⊆ range i ∧ (0 : (affineSpan ℝ C).direction) ∈ interior (i ⁻¹' C) := by
  let A := affineSpan ℝ C
  obtain ⟨x, hx⟩ := hne
  let : Nonempty A := ⟨⟨x, subset_affineSpan ℝ C hx⟩⟩
  obtain ⟨_, ⟨z, hz, rfl⟩⟩ := Set.Nonempty.intrinsicInterior hC (show C.Nonempty from ⟨x, hx⟩)
  let e : A.direction ≃ᵃⁱ[ℝ] A := AffineIsometryEquiv.vaddConst ℝ z
  let i := A.subtypeₐᵢ.comp e.toAffineIsometry
  refine ⟨i, ?_, ?_⟩
  · intro y hy
    let y' : A := ⟨y, subset_affineSpan ℝ C hy⟩
    obtain ⟨v, hv⟩ := e.surjective y'
    exact ⟨v, congrArg Subtype.val hv⟩
  · let B : Set A := Subtype.val ⁻¹' C
    change 0 ∈ interior (e.toHomeomorph ⁻¹' B)
    rw [← e.toHomeomorph.preimage_interior]
    change e 0 ∈ interior B
    simpa [e] using hz

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_Width
attribute [-instance] _root_.OAI.SphericalPerceptronFreeEnergy.instIsProbabilityMeasureRadialSpaceCanonicalRadialMassOfNatReal _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Mean width of a finite Euclidean configuration

We use the Gaussian normalization of the manuscript. The first variation when a
site leaves the origin is an integral over the directions supported at the origin.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem support_insert (S : Finset E) (hS : S.Nonempty) (v u : E) :
    support (insert v S) (Finset.insert_nonempty v S) u =
      max ⟪u, v⟫ (support S hS u) :=
  Finset.sup'_insert hS _

theorem support_nonneg_of_zero_mem {S : Finset E} (h0 : 0 ∈ S) (u : E) :
    0 ≤ support S ⟨0, h0⟩ u := by
  simpa only [support, inner_zero_right] using S.le_sup' (fun x ↦ ⟪u, x⟫) h0

theorem mem_normalConeAtZero_iff {S : Finset E} (h0 : 0 ∈ S) (u : E) :
    u ∈ normalConeAtZero S ↔ support S ⟨0, h0⟩ u = 0 := by
  change (∀ x ∈ S, ⟪u, x⟫ ≤ 0) ↔ _
  rw [← Finset.sup'_le_iff ⟨0, h0⟩ (fun x ↦ ⟪u, x⟫)]
  exact ⟨(le_antisymm · (support_nonneg_of_zero_mem h0 u)), Eq.le⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem measurableSet_normalConeAtZero (S : Finset E) : MeasurableSet (normalConeAtZero S) := by
  have heq : normalConeAtZero S = ⋂ x ∈ (S : Set E), {u : E | ⟪u, x⟫ ≤ 0} := by
    ext
    simp [normalConeAtZero]
  rw [heq]
  exact .biInter S.countable_toSet fun x _ ↦
    measurableSet_le (f := fun u : E ↦ ⟪u, x⟫) (by fun_prop) measurable_const

/-- The exact width increment upon adjoining a site to a dilation. -/
theorem meanWidth_insert_smul_sub (S : Finset E) (hS : S.Nonempty) (v : E)
    {a : ℝ} (ha : 0 ≤ a) :
    meanWidth (insert v (S.image (a • ·))) (Finset.insert_nonempty _ _) -
      meanWidth (S.image (a • ·)) (hS.image _) =
    Real.sqrt (2 * Real.pi) *
      ∫ u, max (⟪u, v⟫ - a * support S hS u) 0 ∂stdGaussian E := by
  unfold meanWidth
  rw [← mul_sub, ← integral_sub (integrable_support _ _) (integrable_support _ _)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  simp only [support_insert _ (hS.image _), support_smul S hS u ha]
  rcases le_total ⟪u, v⟫ (a * support S hS u) with h | h
  · simp [max_eq_right h, max_eq_right (sub_nonpos.mpr h)]
  · simp [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]

private theorem tendsto_max_sub_mul (b : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun a : ℝ ↦ max (b - a * s) 0) atTop
      (𝓝 (if s = 0 then max b 0 else 0)) := by
  by_cases h : s = 0
  · simp [h]
  · simp only [h, ite_false, if_false]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (b / s)] with a ha
    exact (max_eq_right (sub_nonpos.mpr ((div_le_iff₀ (lt_of_le_of_ne hs (Ne.symm h))).mp ha))).symm

/-- The large-dilation limit in the width-marginal formula, using the equivalent
Gaussian integral of the support function. -/
theorem tendsto_meanWidth_insert_smul_sub {S : Finset E} (h0 : 0 ∈ S) (v : E) :
    Tendsto (fun a : ℝ ↦
      meanWidth (insert v (S.image (a • ·))) (Finset.insert_nonempty _ _) -
        meanWidth (S.image (a • ·)) (Finset.Nonempty.image ⟨0, h0⟩ _)) atTop
      (𝓝 (Real.sqrt (2 * Real.pi) *
        ∫ u in normalConeAtZero S, max ⟪u, v⟫ 0 ∂stdGaussian E)) := by
  have hS : S.Nonempty := ⟨0, h0⟩
  have hv : Integrable (fun u : E ↦ ⟪u, v⟫) (stdGaussian E) :=
    (IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const v
  rw [← integral_indicator (measurableSet_normalConeAtZero S)]
  apply Filter.Tendsto.congr' _ (tendsto_const_nhds.mul
    (tendsto_integral_filter_of_dominated_convergence (fun u : E ↦ max ⟪u, v⟫ 0)
      (μ := stdGaussian E) (F := fun (a : ℝ) u ↦ max (⟪u, v⟫ - a * support S hS u) 0)
      ?_ ?_ (hv.sup (integrable_const 0)) ?_))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
    exact (meanWidth_insert_smul_sub S hS v ha).symm
  · exact .of_forall fun a ↦
      ((hv.sub ((integrable_support S hS).const_mul a)).sup (integrable_const 0)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
    refine ae_of_all _ fun u ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le_max (sub_le_self _ (mul_nonneg ha (support_nonneg_of_zero_mem h0 u))) le_rfl
  · refine ae_of_all _ fun u ↦ ?_
    simpa only [Set.indicator_apply, mem_normalConeAtZero_iff h0] using
      tendsto_max_sub_mul ⟪u, v⟫ (support_nonneg_of_zero_mem h0 u)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_WidthSphere
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Surface measure in the flat diagonal law

The area measure on the unit sphere is scaled by the reciprocal of the mean
support of a unit segment, so that every segment has width equal to its length.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory Metric AffineBernstein
open scoped ENNReal InnerProductSpace

section
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local notation "S" => sphere (0 : E) 1
local notation "σ₀" => Measure.toSphere (volume : Measure E)

theorem segmentMoment_pos (e : S) : 0 < segmentMoment e := by
  have he : ‖(e : E)‖ = 1 := by simp
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := e)
  · exact continuous_const.max (continuous_subtype_val.inner continuous_const)
  · exact HasCompactSupport.of_compactSpace _
  · exact fun _ ↦ le_max_left _ _
  · simp [he]

instance instIsOpenPosMeasureElemSphereOfNatRealWidthSphereMeasure (e : S) : Measure.IsOpenPosMeasure (widthSphereMeasure e) :=
  Measure.isOpenPosMeasure_smul σ₀ (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr (segmentMoment_pos e)))

end
end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_AngularWidth
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Gaussian and spherical forms of mean width -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open MeasureTheory ProbabilityTheory Metric
open scoped ENNReal RealInnerProductSpace
section

section Coordinates
open SphericalPerceptronFreeEnergy

private theorem exists_gaussian_radial_factor (d : ℕ) :
    ∃ k : ℝ, ∀ (f : Spin (d+1) → ℝ) (_ : Measurable f)
      (_ : ∀ (r : ℝ), 0 < r → ∀ x, f (r • x) = r * f x),
      (∫ x, f x ∂stdGaussian (Spin (d+1))) =
        k * ∫ n : sphere (0 : Spin (d+1)) 1, f n.1 ∂(volume : Measure (Spin (d+1))).toSphere := by
  let R := Set.Ioi (0 : ℝ)
  let S := sphere (0 : Spin (d+1)) 1
  let μ := gaussianRadiusLaw d
  let ν := (volume : Measure (Spin (d+1))).toSphere
  let ρ : Measure (R × S) := μ.prod (unitSphereLaw (d+1))
  let scale : R × S → Spin (d+1) := fun p ↦ p.1.1 • p.2.1
  have hm : Measurable scale := measurable_fst.subtype_val.smul measurable_snd.subtype_val
  have he : ρ.map scale = stdGaussian (Spin (d+1)) := by
    apply Measure.ext_of_lintegral
    intro g hg
    rw [lintegral_map hg hm, stdGaussian_polar_lintegral d g hg]
    exact lintegral_prod _ (hg.comp hm).aemeasurable
  refine ⟨(∫ r : R, r.1 ∂μ) * (ν Set.univ)⁻¹.toReal, ?_⟩
  intro f hf hscale
  rw [← he, integral_map hm.aemeasurable hf.aestronglyMeasurable]
  change (∫ p : R × S, f (p.1.1 • p.2.1) ∂μ.prod _) = _
  have hsplit (p : R × S) : f (p.1.1 • p.2.1) = p.1.1 * f p.2.1 := hscale _ p.1.2 _
  simp only [hsplit]
  rw [integral_prod_mul (fun r : R ↦ r.1) (fun n : S ↦ f n.1), unitSphereLaw, integral_smul_measure, smul_eq_mul, mul_assoc]

end Coordinates

open AffineBernstein
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local notation "S" => sphere (0 : E) 1
local notation "σ₀" => Measure.toSphere (volume : Measure E)

private theorem exists_gaussian_factor (e : S) :
    ∃ k : ℝ, ∀ (f : E → ℝ) (_ : Measurable f)
      (_ : ∀ (r : ℝ), 0 < r → ∀ x, f (r • x) = r * f x),
      (∫ x, f x ∂stdGaussian E) = k * ∫ n : S, f n.1 ∂σ₀ := by
  have hne : (e : E) ≠ 0 := by
    intro h
    have he : ‖(e : E)‖ = 1 := by simp
    simp [h] at he
  let _ : Nontrivial E := ⟨_, _, hne⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := ℝ) (M := E)).ne'
  let g : EuclideanSpace ℝ (Fin (d+1)) ≃ₗᵢ[ℝ] E := by
    change EuclideanSpace ℝ (Fin d.succ) ≃ₗᵢ[ℝ] E
    rw [← hd]
    exact (stdOrthonormalBasis ℝ E).repr.symm
  obtain ⟨k, hk⟩ := exists_gaussian_radial_factor d
  refine ⟨k, fun f hf hscale ↦ ?_⟩
  have hgm : MeasurePreserving g (stdGaussian _) (stdGaussian E) :=
    ⟨g.continuous.measurable, stdGaussian_map g⟩
  have h₁ := hgm.integral_comp g.toHomeomorph.measurableEmbedding f
  have h₂ := (linearIsometrySphere_measurePreserving g).integral_comp
    (linearIsometrySphereHomeomorph g).measurableEmbedding (fun n : S ↦ f n.1)
  rw [← h₁, ← h₂]
  exact hk (f ∘ g) (hf.comp g.continuous.measurable) (fun r hr x ↦ by
    simp only [Function.comp_apply, map_smul, hscale r hr])

/-- The normalized spherical integral agrees with the Gaussian width integral for
any measurable, positively homogeneous integrand of degree one. -/
theorem gaussian_integral_eq_widthSphereMeasure (e : S) (f : E → ℝ) (hf : Measurable f)
    (hscale : ∀ (r : ℝ), 0 < r → ∀ x, f (r • x) = r * f x) :
    Real.sqrt (2 * Real.pi) * (∫ x, f x ∂stdGaussian E) =
      ∫ n : S, f n.1 ∂widthSphereMeasure e := by
  classical
  obtain ⟨k, hk⟩ := exists_gaussian_factor e
  let seg (x : E) := max 0 ⟪x, (e : E)⟫
  have hseg : Real.sqrt (2 * Real.pi) * (∫ x, seg x ∂stdGaussian E) = 1 := by
    simpa only [meanWidth, support, Finset.sup'_insert (Finset.singleton_nonempty _),
      Finset.sup'_singleton, inner_zero_right, dist_zero_left, seg,
      mem_sphere_zero_iff_norm.mp e.prop] using meanWidth_pair (0 : E) (e : E)
  have hmoment := hk seg (measurable_const.max (by fun_prop)) (fun r hr x ↦ by
    simp [seg, real_inner_smul_left, mul_max_of_nonneg _ _ hr.le])
  change (∫ x, seg x ∂stdGaussian E) = k * segmentMoment e at hmoment
  rw [hmoment, ← mul_assoc] at hseg
  have hcal : Real.sqrt (2 * Real.pi) * k = (segmentMoment e)⁻¹ := by
    rw [← one_div, eq_div_iff (segmentMoment_pos e).ne']
    exact hseg
  rw [hk f hf hscale, ← mul_assoc, hcal, widthSphereMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (segmentMoment_pos e).le), smul_eq_mul]

/-- The normal-cone increment on the unit sphere in the width-marginal formula. -/
theorem gaussian_normalConeIntegral_eq_sphereIntegral (e : S) (T : Finset E) (v : E) :
    Real.sqrt (2 * Real.pi) * (∫ w in normalConeAtZero T, max ⟪w, v⟫ 0 ∂stdGaussian E) =
      ∫ n : S in Subtype.val ⁻¹' normalConeAtZero T,
        max ⟪(n : E), v⟫ 0 ∂widthSphereMeasure e := by
  classical
  let C := normalConeAtZero T
  have hm : MeasurableSet C := measurableSet_normalConeAtZero T
  have hs (r : ℝ) (hr : 0 < r) (x : E) : r • x ∈ C ↔ x ∈ C := by
    change (∀ v ∈ T, ⟪r • x, v⟫ ≤ 0) ↔ (∀ v ∈ T, ⟪x, v⟫ ≤ 0)
    simp only [real_inner_smul_left, mul_nonpos_iff, hr.le, not_le_of_gt hr,
      true_and, false_and, or_false]
  have h := gaussian_integral_eq_widthSphereMeasure e
    (C.indicator fun w ↦ max ⟪w, v⟫ 0) ((by fun_prop : Measurable (fun w ↦ max ⟪w, v⟫ 0)).indicator hm)
    (fun r hr x ↦ by
      by_cases hx : x ∈ C
      · simp [Set.indicator_of_mem hx, Set.indicator_of_mem ((hs r hr x).2 hx),
          real_inner_smul_left, mul_max_of_nonneg _ _ hr.le]
      · simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt (hs r hr x).1 hx)])
  rw [← integral_indicator hm, ← integral_indicator (hm.preimage measurable_subtype_coe)]
  exact h

/-- Translation adds a linear function to the support. Its Gaussian expectation vanishes. -/
theorem meanWidth_translate [DecidableEq E] (T : Finset E) (hT : T.Nonempty) (a : E) :
    meanWidth (T.image (· + a)) (hT.image _) = meanWidth T hT := by
  have heq (u : E) : support (T.image (· + a)) (hT.image _) u =
      support T hT u + ⟪u, a⟫ := by
    simp only [support, Finset.sup'_image, Function.comp_apply, inner_add_right,
      Finset.sup'_add]
  have hlin : (∫ u, ⟪u, a⟫ ∂stdGaussian E) = 0 := by
    simpa only [innerSL_apply_apply, real_inner_comm a] using
      integral_strongDual_stdGaussian (innerSL ℝ a)
  simp only [meanWidth, heq, integral_add (integrable_support T hT)
    ((IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const a), hlin, add_zero]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- Embedding the sites linearly and isometrically preserves their mean width,
including when the ambient dimension increases. -/
theorem meanWidth_linearIsometry [DecidableEq F] (i : E →ₗᵢ[ℝ] F)
    (T : Finset E) (hT : T.Nonempty) :
    meanWidth (T.image i) (hT.image _) = meanWidth T hT := by
  let p := ContinuousLinearMap.adjoint i.toContinuousLinearMap
  have hmap : (stdGaussian F).map p = stdGaussian E := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_apply, integral_map p.continuous.aemeasurable (by fun_prop)]
    simp only [p, ContinuousLinearMap.adjoint_inner_left]
    change charFun (stdGaussian F) (i t) = charFun (stdGaussian E) t
    simp [charFun_stdGaussian]
  have heq (u : F) : support (T.image i) (hT.image _) u = support T hT (p u) := by
    simp only [support, Finset.sup'_image, Function.comp_apply, p,
      ContinuousLinearMap.adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap]
  have h := integral_map p.continuous.aemeasurable
    (f := support T hT) (μ := stdGaussian F) (by
      rw [hmap]
      exact (integrable_support T hT).aestronglyMeasurable)
  rw [hmap] at h
  simp only [meanWidth, heq, h]

/-- The support-integral mean width is invariant under affine isometric embeddings. -/
theorem meanWidth_affineIsometry [DecidableEq F] (i : E →ᵃⁱ[ℝ] F)
    (T : Finset E) (hT : T.Nonempty) :
    meanWidth (T.image i) (hT.image _) = meanWidth T hT := by
  have heq : T.image i = (T.image i.linearIsometry).image (· + i 0) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro x _
    simpa using i.map_vadd (0 : E) x
  rw [show meanWidth (T.image i) (hT.image _) =
      meanWidth ((T.image i.linearIsometry).image (· + i 0)) ((hT.image _).image _) by simp only [← heq],
    meanWidth_translate _ (hT.image _) _, meanWidth_linearIsometry i.linearIsometry T hT]

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_SpineConditioning
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Conditioning a finite family of tips on a spine

These are the finite, deterministic inequalities used before taking
expectations in the proof of Theorem `thm:student`. Tips may coincide with each other or
with points of the spine.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {α ι : Type*} [DecidableEq α] {δ : Finset α → ℝ}

/-- The price of adding all the tips to the spine is bounded by the
sum of their individual increments at the spine. -/
theorem conditioning_union_image_le_of_nonempty
    (hmono : ∀ ⦃S T : Finset α⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsub : IntersectingSubmodular δ) {B : Finset α} (hB : B.Nonempty)
    (s : Finset ι) (tip : ι → α) :
    δ (B ∪ s.image tip) ≤ δ B + ∑ i ∈ s, (δ (insert (tip i) B) - δ B) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.image_insert, Finset.union_insert, Finset.sum_insert hi]
    by_cases hx : tip i ∈ B ∪ s.image tip
    · rw [Finset.insert_eq_of_mem hx]
      have hinc : δ B ≤ δ (insert (tip i) B) := hmono hB (Finset.subset_insert _ _)
      linarith
    · have hinc := intersectingSubmodular_iff_diminishingIncrements.mp hsub
          (I := B) (A := B ∪ s.image tip) hB Finset.subset_union_left hx
      linarith

/-- Conditioning with monotonicity on all finite sets. -/
theorem conditioning_union_image_le (hmono : Monotone δ)
    (hsub : IntersectingSubmodular δ) {B : Finset α} (hB : B.Nonempty)
    (s : Finset ι) (tip : ι → α) :
    δ (B ∪ s.image tip) ≤ δ B + ∑ i ∈ s, (δ (insert (tip i) B) - δ B) :=
  conditioning_union_image_le_of_nonempty (fun _ _ _ h => hmono h) hsub hB s tip

/-- The conditioning bound for the tips alone, including repeated tips. -/
theorem conditioning_image_le (hmono : Monotone δ)
    (hsub : IntersectingSubmodular δ) {B : Finset α} (hB : B.Nonempty)
    (s : Finset ι) (tip : ι → α) :
    δ (s.image tip) ≤ δ B + ∑ i ∈ s, (δ (insert (tip i) B) - δ B) :=
  (hmono Finset.subset_union_right).trans (conditioning_union_image_le hmono hsub hB s tip)

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_Book
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The metric of the three-page book

The positive coordinate axes in three-dimensional ℓ¹ realize the metric
tripod. Taking its Euclidean metric product with the spine identifies the
three copies of the spine. We compute the distances used for the three tips
and the two base points in the finite-rank argument.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open WithLp
open scoped NNReal

private theorem sqrt_scaled_sum_sq (a b c : ℝ) (ha : 0 ≤ a) :
    Real.sqrt ((a * b) ^ 2 + (a * c) ^ 2) = a * Real.sqrt (b ^ 2 + c ^ 2) := by
  rw [show (a * b) ^ 2 + (a * c) ^ 2 = a ^ 2 * (b ^ 2 + c ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

/-- Reflect one tip across the common facet. The Euclidean segment from the
reflected tip to the other tip crosses the facet at a point between the feet.
Only distances in each individual page enter this upper bound. -/
theorem dist_le_reflected_path {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [PseudoMetricSpace X] {x y : X} {p q : E} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (facet : E → X)
    (hx : ∀ z ∈ segment ℝ p q, dist x (facet z) = Real.sqrt (dist p z ^ 2 + r ^ 2))
    (hy : ∀ z ∈ segment ℝ p q, dist (facet z) y = Real.sqrt (dist z q ^ 2 + s ^ 2)) :
    dist x y ≤ Real.sqrt (dist p q ^ 2 + (r + s) ^ 2) := by
  let t := r / (r + s)
  have ht : 0 ≤ t := div_nonneg hr (add_nonneg hr hs)
  have ht₁ : t ≤ 1 := by
    rcases (add_nonneg hr hs).eq_or_lt with h | h
    · simp [t, ← h]
    · exact (div_le_one h).mpr (by linarith)
  have hr' : t * (r + s) = r := by
    rcases (add_nonneg hr hs).eq_or_lt with h | h
    · rw [← h, mul_zero]
      linarith
    · exact div_mul_cancel₀ r h.ne'
  have hs' : (1 - t) * (r + s) = s := by linarith
  let z := AffineMap.lineMap p q t
  have hz : z ∈ segment ℝ p q := lineMap_mem_segment ℝ p q ⟨ht, ht₁⟩
  have hx' : dist x (facet z) = t * Real.sqrt (dist p q ^ 2 + (r + s) ^ 2) := by
    rw [hx z hz, dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg ht]
    conv_lhs => rw [← hr']
    exact sqrt_scaled_sum_sq _ _ _ ht
  have hy' : dist (facet z) y = (1 - t) * Real.sqrt (dist p q ^ 2 + (r + s) ^ 2) := by
    rw [hy z hz, dist_lineMap_right, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht₁)]
    conv_lhs => rw [← hs']
    exact sqrt_scaled_sum_sq _ _ _ (sub_nonneg.mpr ht₁)
  calc
    dist x y ≤ dist x (facet z) + dist (facet z) y := dist_triangle _ _ _
    _ = _ := by rw [hx', hy']; ring

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_FacetCube
attribute [-instance] _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coordinate cubes and their upper facets

At a relative interior point of a facet, each tangent line stays in that facet
for all sufficiently small positive and negative parameters.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set
open scoped Topology InnerProductSpace

section

variable {ι : Type*} [Fintype ι]

variable [DecidableEq ι]

/-- If the charts agree on the unit facet, the distance in either chart
has the Euclidean value along each small tangent segment in that facet. -/
theorem eventually_tangent_line_facet_distance
    {C : Set (EuclideanSpace ℝ ι)} {f : EuclideanSpace ℝ ι → ℝ}
    {p : EuclideanSpace ℝ ι} {r : ℝ} {i : ι}
    (hC : coordinateCube ι 1 ⊆ C) (hn : p i = 1)
    (ht : ∀ j, j ≠ i → p j ∈ Ioo (-1 : ℝ) 1)
    (hf : ∀ x ∈ upperUnitCubeFacet i, f x = ‖x - (p + r • EuclideanSpace.single i 1)‖) :
    ∀ v : EuclideanSpace ℝ ι, ⟪v, EuclideanSpace.single i 1⟫_ℝ = 0 →
      ∀ᶠ t : ℝ in 𝓝 0, p + t • v ∈ C ∧
        f (p + t • v) = ‖(p + t • v) - (p + r • EuclideanSpace.single i 1)‖ := by
  intro v hv
  have hvi : v i = 0 := by simpa [EuclideanSpace.inner_single_right] using hv
  have normal (t : ℝ) : (p + t • v) i = 1 := by
    simp [PiLp.add_apply, PiLp.smul_apply, hvi, hn]
  have hcube : ∀ᶠ t : ℝ in 𝓝 0, p + t • v ∈ coordinateCube ι 1 := by
    apply eventually_all.mpr
    intro j
    by_cases h : j = i
    · subst j
      exact Eventually.of_forall fun t ↦ by simp [normal]
    · have hc : ContinuousAt (fun t : ℝ ↦ p j + t * v j) 0 :=
        continuous_const.continuousAt.add (continuousAt_id.mul continuousAt_const)
      have h0 : p j + 0 * v j ∈ Ioo (-1 : ℝ) 1 := by simpa using ht j h
      have hnear : ∀ᶠ t : ℝ in 𝓝 0, p j + t * v j ∈ Ioo (-1 : ℝ) 1 :=
        hc (Ioo_mem_nhds h0.1 h0.2)
      exact hnear.mono fun _ hx ↦ Ioo_subset_Icc_self hx
  filter_upwards [hcube] with t ht
  exact ⟨hC ht, hf _ ⟨ht, normal t⟩⟩

omit [Fintype ι] in
/-- Extending any point of the upper facet upwards by at most one stays in the
doubled cube. -/
theorem outward_tip_mem_coordinateCube_two {i : ι} {p : EuclideanSpace ℝ ι}
    (hp : p ∈ upperUnitCubeFacet i) {r : ℝ} (hr : r ∈ Icc 0 1) :
    p + r • EuclideanSpace.single i 1 ∈ coordinateCube ι 2 := by
  intro j
  have hj := hp.1 j
  by_cases heq : j = i
  · subst j
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ite_true, if_true,
      smul_eq_mul, mul_one, hp.2, mem_Icc]
    constructor <;> linarith [hr.1, hr.2]
  · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ite_eq_right_iff.mpr (fun h ↦ (heq h).elim),
      smul_zero, add_zero]
    exact Icc_subset_Icc (by norm_num) (by norm_num) hj

/-- Approximate a boundary foot by feet in the relative interior of its facet. -/
theorem exists_seq_in_facet_relative_interior {i : ι} {p : EuclideanSpace ℝ ι}
    (hp : p ∈ upperUnitCubeFacet i) :
    ∃ u : ℕ → EuclideanSpace ℝ ι, Tendsto u atTop (𝓝 p) ∧
      ∀ n, u n ∈ upperUnitCubeFacet i ∧ ∀ j, j ≠ i → u n j ∈ Ioo (-1 : ℝ) 1 := by
  let a (n : ℕ) : ℝ := 1 / (n + 1)
  let e := EuclideanSpace.single i (1 : ℝ)
  let u (n : ℕ) := a n • e + (1 - a n) • p
  have ha : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨u, ?_, fun n ↦ ?_⟩
  · simpa [u] using (ha.smul (tendsto_const_nhds (x := e))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).sub ha |>.smul (tendsto_const_nhds (x := p)))
  · have ha0 : 0 < a n := by dsimp [a] <;> positivity
    have ha1 : a n ≤ 1 := by dsimp [a]; rw [div_le_one (by positivity)]; norm_cast; omega
    have normal : u n i = 1 := by
      simp [u, e, PiLp.add_apply, PiLp.smul_apply, hp.2]
    have ht j (hj : j ≠ i) : u n j ∈ Ioo (-1 : ℝ) 1 := by
      have h := hp.1 j
      simp only [u, e, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
        ite_eq_right_iff.mpr (fun h ↦ (hj h).elim), smul_eq_mul, mem_Ioo]
      constructor
      · linarith [mul_le_mul_of_nonneg_left h.1 (sub_nonneg.mpr ha1)]
      · linarith [mul_le_mul_of_nonneg_left h.2 (sub_nonneg.mpr ha1)]
    refine ⟨⟨fun j ↦ ?_, normal⟩, ht⟩
    by_cases hj : j = i
    · simp [hj, normal]
    · exact Ioo_subset_Icc_self (ht j hj)

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_BookCAT0
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Geodesic uniqueness and squared-distance convexity on the doubled cubes

We use the repository's metric triangle-comparison formulation of CAT(0).
Its squared-distance inequality yields the midpoint identification and the
agreement on the inner cube used in the proof of the book theorem.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set SharpIntegralFillings

variable {X : Type*} [MetricSpace X]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C : Set E} {f g : E → X}

/-- On a convex isometric patch, the squared distance to any ambient point
is strongly convex with parameter two. -/
theorem cat0_patch_strongConvexOn_dist_sq (hX : IsCAT0 X) (hc : Convex ℝ C)
    (hf : ∀ x ∈ C, ∀ y ∈ C, dist (f x) (f y) = dist x y) (q : X) :
    StrongConvexOn C 2 (fun x ↦ dist (f x) q ^ 2) := by
  obtain ⟨γ, _, hγ⟩ := hX.exists_squared_distance_convex
  refine ⟨hc, ?_⟩
  intro x hx y hy a b ha hb hab
  have ht : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have h := hγ (f x) (f y) q b ht
  rw [map_lineMap_eq_fraction hγ hc hf hx hy ht, AffineMap.lineMap_apply_module,
    show 1 - b = a by linarith, hf x hx y hy, dist_eq_norm] at h
  simpa [mul_comm b a] using h

omit [NormedSpace ℝ E] in
/-- Distance to a fixed point is 1-Lipschitz on an isometric patch. -/
theorem patch_lipschitzOn_dist
    (hf : ∀ x ∈ C, ∀ y ∈ C, dist (f x) (f y) = dist x y) (q : X) :
    LipschitzOnWith 1 (fun x ↦ dist (f x) q) C := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  simpa [hf _ hx _ hy] using dist_dist_dist_le_left (f x) (f y) q

/-- Distance to a fixed point is convex on a Euclidean patch in a CAT(0) space. -/
theorem cat0_patch_convexOn_dist (hX : IsCAT0 X) (hc : Convex ℝ C)
    (hf : ∀ x ∈ C, ∀ y ∈ C, dist (f x) (f y) = dist x y) (q : X) :
    ConvexOn ℝ C (fun x ↦ dist (f x) q) := by
  refine ⟨hc, ?_⟩
  intro x hx y hy a b ha hb hab
  have hstrong := (cat0_patch_strongConvexOn_dist_sq hX hc hf q).2 hx hy ha hb hab
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self, one_mul,
    smul_eq_mul] at hstrong
  have hd := abs_dist_sub_le (f x) (f y) q
  rw [hf _ hx _ hy, dist_eq_norm] at hd
  have hsquare := (sq_le_sq' (abs_le.mp hd).1 (abs_le.mp hd).2)
  have hprod := mul_le_mul_of_nonneg_left hsquare (mul_nonneg ha hb)
  simp only [smul_eq_mul]
  refine (sq_le_sq₀ dist_nonneg
    (add_nonneg (mul_nonneg ha dist_nonneg) (mul_nonneg hb dist_nonneg))).mp ?_
  apply hstrong.trans
  calc
    _ ≤ a * dist (f x) q ^ 2 + b * dist (f y) q ^ 2 -
        a * b * (dist (f x) q - dist (f y) q) ^ 2 := by linarith
    _ = _ := by rw [show a = 1 - b by linarith]; ring

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_BookSlabs
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The bounded book in a doubled cube

The common upper facet supplies the spine. Its inward slab lies in both charts,
and each chart supplies a separate outward slab. Their cross-distance formula
identifies the metric on their union with the metric on the bounded book.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open Set
open scoped NNReal

variable {ι X : Type*} [Fintype ι] [MetricSpace X]

private theorem slabCoordinates_dist_sq (p q : EuclideanSpace ℝ ι) (r s : ℝ) :
    dist (slabCoordinates p r) (slabCoordinates q s) ^ 2 =
      (r - s) ^ 2 + dist p q ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fintype.sum_option, EuclideanSpace.dist_sq_eq]
  change dist (1 + r) (1 + s) ^ 2 + _ = _
  rw [Real.dist_eq, add_sub_add_left_eq_sub, sq_abs]
  rfl

private theorem slabCoordinates_in_cube {p : EuclideanSpace ℝ ι} (hp : ‖p‖ ≤ 1)
    {a t : ℝ} (ha : 1 ≤ a) (ht : 1 + t ∈ Icc (-a) a) :
    slabCoordinates p t ∈ coordinateCube (Option ι) a := by
  rintro (_ | j)
  · exact ht
  · have h : |p j| ≤ a := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le p j).trans (hp.trans ha)
    exact abs_le.mp h

private theorem slabCoordinates_facet {p : EuclideanSpace ℝ ι} (hp : ‖p‖ ≤ 1) :
    slabCoordinates p 0 ∈ upperUnitCubeFacet none :=
  ⟨slabCoordinates_in_cube hp le_rfl (by norm_num), by change 1 + 0 = (1 : ℝ); ring⟩

variable [DecidableEq ι]

omit [Fintype ι] in
private theorem slabCoordinates_translate (p : EuclideanSpace ℝ ι) (t : ℝ) :
    slabCoordinates p 0 + t • EuclideanSpace.single none 1 = slabCoordinates p t := by
  apply PiLp.ext
  rintro (_ | j) <;> simp [slabCoordinates, PiLp.add_apply, PiLp.smul_apply]

/-- Two isometric doubled cubes agreeing on their unit cube contain a unit
three-page book whenever their outward slabs have the reflected Euclidean
cross distances. -/
theorem exists_isometry_boundedBook_of_cross_distances {b c : EuclideanSpace ℝ (Option ι) → X}
    (hb : ∀ u ∈ coordinateCube _ 2, ∀ v ∈ coordinateCube _ 2, dist (b u) (b v) = dist u v)
    (hc : ∀ u ∈ coordinateCube _ 2, ∀ v ∈ coordinateCube _ 2, dist (c u) (c v) = dist u v)
    (hbc : (coordinateCube _ 1).EqOn b c)
    (hcross : ∀ {p q : EuclideanSpace ℝ (Option ι)}, p ∈ upperUnitCubeFacet none →
      q ∈ upperUnitCubeFacet none → ∀ {r s : ℝ}, r ∈ Icc 0 1 → s ∈ Icc 0 1 →
      dist (b (p + r • EuclideanSpace.single none 1)) (c (q + s • EuclideanSpace.single none 1)) ^ 2 =
        dist p q ^ 2 + (r + s) ^ 2) :
    ∃ f : boundedBook (EuclideanSpace ℝ ι) → X, Isometry f := by
  have repr (x : boundedBook (EuclideanSpace ℝ ι)) :
      ∃ i r, bookPoint i r x.val.snd = x.val := by
    obtain ⟨i, r, hir⟩ := x.val.fst.property
    exact ⟨i, r, (WithLp.equiv 2 _).injective (Prod.ext (Subtype.ext hir.symm) rfl)⟩
  choose i r hir using repr
  have mem (x : boundedBook (EuclideanSpace ℝ ι)) :
      r x ≤ 1 ∧ ‖x.val.snd‖ ≤ 1 := by
    apply (bookPoint_mem_boundedBook _ _ _).mp
    rw [hir]
    exact x.property
  have outward (p : EuclideanSpace ℝ ι) (hp : ‖p‖ ≤ 1) (h : ℝ≥0) (hh : h ≤ 1) :
      slabCoordinates p h ∈ coordinateCube _ 2 ∧
      slabCoordinates p (-(h : ℝ)) ∈ coordinateCube _ 2 ∧
      slabCoordinates p (-(h : ℝ)) ∈ coordinateCube _ 1 := by
    have hle : (h : ℝ) ≤ 1 := hh
    have hge := h.property
    refine ⟨slabCoordinates_in_cube hp (by norm_num) ?_,
      slabCoordinates_in_cube hp (by norm_num) ?_, slabCoordinates_in_cube hp le_rfl ?_⟩ <;>
      constructor <;> linarith
  have bc (p q : EuclideanSpace ℝ ι) (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1)
      (r s : ℝ≥0) (hr : r ≤ 1) (hs : s ≤ 1) :
      dist (b (slabCoordinates p r)) (c (slabCoordinates q s)) ^ 2 =
        ((r : ℝ) + s) ^ 2 + dist p q ^ 2 := by
    have h := hcross (slabCoordinates_facet hp) (slabCoordinates_facet hq)
      (show (r : ℝ) ∈ Icc 0 1 from ⟨r.property, hr⟩)
      (show (s : ℝ) ∈ Icc 0 1 from ⟨s.property, hs⟩)
    simpa only [slabCoordinates_translate, slabCoordinates_dist_sq, sub_self, zero_pow (by decide : 2 ≠ 0),
      zero_add, add_comm] using h
  refine ⟨fun x ↦ slabPage b c (i x) (r x) x.val.snd, Isometry.of_dist_eq fun x y ↦ ?_⟩
  set p := x.val.snd
  set q := y.val.snd
  let a := r x
  let d := r y
  have hX := outward p (mem x).2 a (mem x).1
  have hY := outward q (mem y).2 d (mem y).1
  have hD : dist x y = Real.sqrt
      ((if i x = i y then |(a : ℝ) - d| else (a : ℝ) + d) ^ 2 + dist p q ^ 2) :=
    (show dist x y = dist (bookPoint (i x) a p) (bookPoint (i y) d q) by rw [hir, hir]; rfl).trans
      (book_dist _ _ _ _ _ _)
  rw [hD, ← Real.sqrt_sq (dist_nonneg (x := slabPage b c (i x) a p)
    (y := slabPage b c (i y) d q))]
  congr 1
  have hinX := hbc hX.2.2
  have hinY := hbc hY.2.2
  have hcrossXY := bc p q (mem x).2 (mem y).2 a d (mem x).1 (mem y).1
  have hcrossYX := bc q p (mem y).2 (mem x).2 d a (mem y).1 (mem x).1
  rw [dist_comm (b _), dist_comm q p, add_comm (d : ℝ)] at hcrossYX
  generalize i x = ix, i y = iy
  fin_cases ix <;> fin_cases iy <;> norm_num [slabPage, sq_abs] <;> first
    | exact hcrossXY
    | exact hcrossYX
    | rw [hb _ hX.1 _ hY.1, slabCoordinates_dist_sq]
    | rw [hc _ hX.1 _ hY.1, slabCoordinates_dist_sq]
    | rw [hb _ hX.2.1 _ hY.2.1, slabCoordinates_dist_sq]; ring
    | rw [hb _ hX.2.1 _ hY.1, slabCoordinates_dist_sq]; ring
    | rw [hb _ hX.1 _ hY.2.1, slabCoordinates_dist_sq]; ring
    | rw [hinX, hc _ hX.2.1 _ hY.1, slabCoordinates_dist_sq]; ring
    | rw [hinY, hc _ hX.1 _ hY.2.1, slabCoordinates_dist_sq]; ring

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_Book_BookNormal
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The outward increment in the three-page construction

Section `sec:book` compares two sphere integrals at an exterior differentiability
point. A strict violation at a test normal persists on a neighborhood of
positive sphere measure. Testing the entire ray of lifted normals then forces
the gradient to have norm one and nonnegative outward component.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Book

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

/-- Removing the region where `h > 0` cannot preserve the integral of a
nonnegative continuous weight at an interior point where that weight is positive. -/
private theorem le_zero_of_integral_comparison {S : Type*}
    [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : Measure S) [μ.IsOpenPosMeasure] {A : Set S} {w h : S → ℝ}
    (hw : Continuous w) (hh : Continuous h) (hw0 : ∀ n, 0 ≤ w n)
    (hI : IntegrableOn w A μ)
    (hcmp : ∫ n in A, w n ∂μ ≤ ∫ n in A ∩ {n | h n ≤ 0}, w n ∂μ)
    {n : S} (hn : A ∈ 𝓝 n) (hnw : 0 < w n) : h n ≤ 0 := by
  by_contra! hn'
  have hnear : Function.support w ∩ (A \ {n | h n ≤ 0}) ∈ 𝓝 n := by
    filter_upwards [hn, continuousAt_const.eventually_lt hw.continuousAt hnw,
      continuousAt_const.eventually_lt hh.continuousAt hn'] with x hx hxw hxh
    exact ⟨hxw.ne', hx, not_le.mpr hxh⟩
  have hpos : 0 < ∫ n in A \ {n | h n ≤ 0}, w n ∂μ :=
    (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hw0)
      (hI.mono_set sdiff_subset)).mpr (μ.measure_pos_of_mem_nhds hnear)
  have hsplit := integral_inter_add_sdiff (μ := μ) (s := A)
    (t := {n | h n ≤ 0}) (measurableSet_le hh.measurable measurable_const) hI
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Euclidean side of equation `eq:book-tangent`. -/
theorem liftedDirection_dist_sq (g v : E) (r M : ℝ) (hg : ‖g‖ ≤ 1) :
    dist (M • liftedDirection g r) (horizontal v) ^ 2 =
      M ^ 2 * r ^ 2 + ‖v‖ ^ 2 + 2 * M * r * ⟪g, v⟫_ℝ := by
  have hsq : 0 ≤ 1 - ‖g‖ ^ 2 := by nlinarith [norm_nonneg g]
  let u : Lift E := WithLp.toLp 2 (-g, Real.sqrt (1 - ‖g‖ ^ 2))
  have hu : ‖u‖ ^ 2 = 1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [u, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hsq]
  have hhor : ‖horizontal v‖ ^ 2 = ‖v‖ ^ 2 := by
    simp [horizontal]
  change dist (M • r • u) (horizontal v) ^ 2 = _
  rw [dist_eq_norm, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_left, mul_pow, mul_pow, hu, hhor]
  simp [u, horizontal, Real.norm_eq_abs, sq_abs]
  ring

/-- The sphere integral comparison in the outward-increment argument forces a
unit gradient with nonnegative component in the outward direction `e`.
Here `r` is the positive distance `f(y)` and `K` can be any compact set
lying strictly below `y` in the `e` direction. -/
theorem unit_gradient_of_outward_integral
    [FiniteDimensional ℝ E] [MeasurableSpace (LiftSphere E)] [BorelSpace (LiftSphere E)]
    (σ : Measure (LiftSphere E)) [IsFiniteMeasure σ] [σ.IsOpenPosMeasure]
    {K : Set E} (hK : IsCompact K) {y e g : E} {r : ℝ}
    (he : ‖e‖ = 1) (hr : 0 < r) (hg : ‖g‖ ≤ 1)
    (hbelow : ∀ z ∈ K, ⟪e, z - y⟫_ℝ < 0)
    (hcmp : ∫ n in normalCone K y, outwardWeight e n ∂σ ≤
      ∫ n in normalCone K y ∩ {n | ⟪(n : Lift E), liftedDirection g r⟫_ℝ ≤ 0},
        outwardWeight e n ∂σ) :
    ‖g‖ = 1 ∧ 0 ≤ ⟪e, g⟫_ℝ := by
  have hweight : Continuous (outwardWeight e) :=
    continuous_const.max (continuous_subtype_val.inner continuous_const)
  have hI := hweight.integrable_of_hasCompactSupport (μ := σ)
    (HasCompactSupport.of_compactSpace _)
  have hray (s : ℝ) :
      -⟪e, g⟫_ℝ + s * Real.sqrt (1 - ‖g‖ ^ 2) ≤ 0 := by
    let v : Lift E := WithLp.toLp 2 (e, s)
    have hv : v ≠ 0 := by
      intro hv
      have he0 : e = 0 := by simpa [v] using congrArg WithLp.fst hv
      simp [he0] at he
    let n : LiftSphere E :=
      ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hv)⟩
    have hsc : 0 < ‖v‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hv)
    have htest (z : E) :
        ⟪(n : Lift E), horizontal z⟫_ℝ = ‖v‖⁻¹ * ⟪e, z⟫_ℝ := by
      simp [n, v, horizontal, real_inner_smul_left]
    have hnK : normalCone K y ∈ 𝓝 n := by
      have hnear := hK.eventually_forall_of_forall_eventually
        (x₀ := n) (P := fun a z => ⟪(a : Lift E), horizontal (z - y)⟫_ℝ < 0)
        (fun z hz => by
          have hc : Continuous (fun p : LiftSphere E × E =>
              ⟪(p.1 : Lift E), horizontal (p.2 - y)⟫_ℝ) := by
            unfold horizontal
            fun_prop
          apply hc.continuousAt.eventually_lt continuousAt_const
          exact (htest (z - y)) ▸ mul_neg_of_pos_of_neg hsc (hbelow z hz))
      exact hnear.mono fun a ha z hz => (ha z hz).le
    have hw : 0 < outwardWeight e n := by
      apply lt_of_lt_of_le _ (le_max_right _ _)
      rw [htest, real_inner_self_eq_norm_sq, he]
      simpa using hsc
    have ht := le_zero_of_integral_comparison σ hweight
      (continuous_subtype_val.inner (continuous_const (y := liftedDirection g r)))
      (fun a => le_max_left _ _) hI.integrableOn hcmp hnK hw
    change ⟪‖v‖⁻¹ • v, r • WithLp.toLp 2 (-g, Real.sqrt (1 - ‖g‖ ^ 2))⟫_ℝ ≤ 0 at ht
    rw [real_inner_smul_left, real_inner_smul_right] at ht
    simpa [v, real_inner_comm, mul_comm] using
      (nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_right ht hsc) hr)
  have hcomponent : 0 ≤ ⟪e, g⟫_ℝ := by simpa using hray 0
  refine ⟨le_antisymm hg ?_, hcomponent⟩
  by_contra! hsmall
  have hsq : 0 < 1 - ‖g‖ ^ 2 := by nlinarith [norm_nonneg g]
  have hroot := Real.sqrt_pos.mpr hsq
  have hlarge := hray ((⟪e, g⟫_ℝ + 1) / Real.sqrt (1 - ‖g‖ ^ 2))
  rw [div_mul_cancel₀ _ hroot.ne'] at hlarge
  linarith

end Book

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_FacetApproach
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Approaching a facet through differentiability points

In the proof of the three-page book theorem the inner cube's facet is inside the
larger cube. Rademacher's theorem can thus be applied on a neighborhood on its
outward side.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set MeasureTheory Module
open scoped Topology InnerProductSpace NNReal

section

/-- A Lipschitz distance function positive at an interior point of the larger
cube has differentiability points tending to that point from the specified side
of a hyperplane. The larger cube can be replaced by any neighborhood of the point. -/
theorem exists_differentiable_seq_above_facet
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} {f : E → ℝ} {K : ℝ≥0} (hf : LipschitzOnWith K f C)
    {p e : E} (hp : p ∈ interior C) (hfp : 0 < f p) (he : ‖e‖ = 1) :
    ∃ y : ℕ → E, Tendsto y atTop (𝓝 p) ∧
      ∀ j, y j ∈ interior C ∧ 0 < ⟪y j - p, e⟫_ℝ ∧
        0 < f (y j) ∧ DifferentiableAt ℝ f (y j) := by
  obtain ⟨g, hg, hfg⟩ := hf.extend_real
  let D := {x : E | DifferentiableAt ℝ g x}
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have hd : Dense D := Measure.dense_of_ae
    (hg.ae_differentiableAt (μ := (Basis.ofVectorSpace ℝ E).addHaar))
  let H := {x : E | 0 < ⟪x - p, e⟫_ℝ}
  have ho : IsOpen H := isOpen_lt continuous_const
    ((continuous_id.sub continuous_const).inner continuous_const)
  have hc : p ∈ closure H := by
    let ray : ℝ → E := fun t ↦ p + t • e
    have hcont : Continuous ray := continuous_const.add (continuous_id.smul continuous_const)
    have h0 : (0 : ℝ) ∈ closure (Ioi 0) := by simp [closure_Ioi]
    have hr : ray '' Ioi 0 ⊆ H := by
      rintro _ ⟨t, ht, rfl⟩
      simpa [ray, H, real_inner_smul_left, real_inner_self_eq_norm_sq, he] using ht
    have := closure_mono hr (image_closure_subset_closure_image hcont (mem_image_of_mem ray h0))
    simpa [ray] using this
  let U := interior C ∩ {x : E | 0 < g x}
  have hu : IsOpen U := isOpen_interior.inter (isOpen_lt continuous_const hg.continuous)
  have hpu : p ∈ U := ⟨hp, show 0 < g p from hfg (interior_subset hp) ▸ hfp⟩
  have hcl : p ∈ closure ((U ∩ H) ∩ D) :=
    closure_minimal (hd.open_subset_closure_inter (hu.inter ho)) isClosed_closure
      (hu.inter_closure ⟨hpu, hc⟩)
  obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.mp hcl
  refine ⟨y, hlim, fun j ↦ ?_⟩
  obtain ⟨⟨⟨hj, hpos⟩, hh⟩, hdiff⟩ := hy j
  refine ⟨hj, hh, (hfg (interior_subset hj)) ▸ hpos, hdiff.congr_of_eventuallyEq ?_⟩
  exact Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hj) hfg

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_SquaredDistance
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Squared distances on a Euclidean page

The CAT(0) squared-distance inequality in Euclidean coordinates says that the
square of the distance function is strongly convex with Mathlib parameter two.
These lemmas pass its first-order bound to a limiting gradient at a facet.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set Filter
open scoped RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {C : Set E} {f : E → ℝ} {x z p : E}

/-- Subtracting the Euclidean squared distance from the CAT(0) squared distance
leaves a convex function on the page, for every choice of origin. -/
theorem convexOn_sq_distance_sub_norm_sq
    (hcat : StrongConvexOn C 2 (fun v ↦ f v ^ 2)) (p : E) :
    ConvexOn ℝ C (fun v ↦ f v ^ 2 - ‖v - p‖ ^ 2) := by
  have h₀ : ConvexOn ℝ C (fun v ↦ f v ^ 2 - ‖v‖ ^ 2) := by
    simpa using strongConvexOn_iff_convex.mp hcat
  refine ⟨h₀.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := h₀.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h
  simp only [smul_eq_mul, norm_sub_sq_real, inner_add_left, real_inner_smul_left]
  nlinarith [congrArg (fun t : ℝ ↦ t * ‖p‖ ^ 2) hab]

variable [CompleteSpace E] {g : E}

/-- The support inequality for a differentiable convex function on a Euclidean page. -/
theorem convex_support_of_hasGradientAt
    (hf : ConvexOn ℝ C f) (hx : x ∈ C) (hg : HasGradientAt f g x) (hz : z ∈ C) :
    f x + ⟪g, z - x⟫ ≤ f z := by
  let γ : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x z
  have hγ : HasFDerivAt f (InnerProductSpace.toDual ℝ E g) (γ 0) := by
    simpa [γ] using hg.hasFDerivAt
  have hline : HasDerivAt (f ∘ γ) ⟪g, z - x⟫ 0 :=
    hγ.comp_hasDerivAt 0 AffineMap.hasDerivAt_lineMap
  have h := (hf.comp_affineMap γ).le_slope_of_hasDerivAt
    (show (0 : ℝ) ∈ γ ⁻¹' C by simpa [γ] using hx)
    (show (1 : ℝ) ∈ γ ⁻¹' C by simpa [γ] using hz) zero_lt_one hline
  simp [slope, γ] at h
  linarith

/-- The gradient of the convex correction to the squared distance. -/
theorem hasGradientAt_sq_distance_sub_norm_sq (hg : HasGradientAt f g x) (p : E) :
    HasGradientAt (fun v ↦ f v ^ 2 - ‖v - p‖ ^ 2)
      ((2 * f x) • g - (2 : ℝ) • (x - p)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (hg.hasFDerivAt.pow 2).sub (((hasFDerivAt_id x).sub_const p).norm_sq)
  convert! h using 1
  all_goals try with_reducible_and_instances rfl
  ext v
  simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

/-- First-order CAT(0) lower bound at a differentiability point in the page. -/
theorem sq_distance_support_of_hasGradientAt
    (hcat : StrongConvexOn C 2 (fun v ↦ f v ^ 2)) (hx : x ∈ C)
    (hg : HasGradientAt f g x) (hz : z ∈ C) :
    f x ^ 2 + 2 * f x * ⟪g, z - x⟫ + ‖z - x‖ ^ 2 ≤ f z ^ 2 := by
  have h := convex_support_of_hasGradientAt (convexOn_sq_distance_sub_norm_sq hcat x) hx
    (hasGradientAt_sq_distance_sub_norm_sq hg x) hz
  simpa [real_inner_smul_left, ← le_sub_iff_add_le] using h

/-- The squared cross-distance inequality at a facet, obtained by passing to
the limit in the support inequalities. Here `e` is the limiting gradient and
`r` the distance from the fixed point on the other page. -/
theorem sq_distance_support_of_tendsto_gradient
    (hcat : StrongConvexOn C 2 (fun v ↦ f v ^ 2)) {y g : ℕ → E} {e : E} {r : ℝ}
    (hy : ∀ n, y n ∈ C) (hd : ∀ n, HasGradientAt f (g n) (y n))
    (hyp : Tendsto y atTop (𝓝 p)) (hfr : Tendsto (fun n ↦ f (y n)) atTop (𝓝 r))
    (hge : Tendsto g atTop (𝓝 e)) (hz : z ∈ C) :
    r ^ 2 + 2 * r * ⟪e, z - p⟫ + ‖z - p‖ ^ 2 ≤ f z ^ 2 := by
  have hzsub : Tendsto (fun n ↦ z - y n) atTop (𝓝 (z - p)) := tendsto_const_nhds.sub hyp
  exact le_of_tendsto (((hfr.pow 2).add
    ((tendsto_const_nhds.mul hfr).mul (hge.inner hzsub))).add (hzsub.norm.pow 2))
    (Eventually.of_forall fun n ↦ sq_distance_support_of_hasGradientAt hcat (hy n) (hd n) hz)

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_Facet
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The limiting gradient on the common facet

At a point in the relative interior of the common facet, the distance function
restricts to the Euclidean distance from a point at positive normal height.
This identifies each unit outward-facing limiting subgradient with the normal.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {C : Set E} {f : E → ℝ} {p e g : E} {r : ℝ}

/-- A subgradient of the distance function at a relative interior point of the
facet annihilates each tangent direction. The neighborhood hypothesis says that
the two charts agree on the facet and that the indicated line stays in it locally. -/
theorem facet_tangential_inner_eq_zero (hr : 0 < r) (he : ‖e‖ = 1)
    (hsupp : ∀ z ∈ C, r + ⟪g, z - p⟫_ℝ ≤ f z)
    {v : E} (hv : ⟪v, e⟫_ℝ = 0)
    (hfacet : ∀ᶠ t : ℝ in 𝓝 0, p + t • v ∈ C ∧
      f (p + t • v) = ‖(p + t • v) - (p + r • e)‖) :
    ⟪g, v⟫_ℝ = 0 := by
  let c := ⟪g, v⟫_ℝ
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, 0 < r + t * c :=
    (isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))).mem_nhds
      (by simpa using hr)
  let Q := fun t : ℝ ↦ t ^ 2 * (‖v‖ ^ 2 - c ^ 2) - t * (2 * r * c)
  have hmin : IsLocalMin Q 0 := by
    filter_upwards [hfacet, hpos] with t ht hrt
    have h := hsupp _ ht.1
    rw [ht.2, add_sub_cancel_left, add_sub_add_left_eq_sub, real_inner_smul_right] at h
    have hsq := pow_le_pow_left₀ hrt.le h 2
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, hv,
      norm_smul, norm_smul, he] at hsq
    simp only [Real.norm_eq_abs, mul_one, mul_zero, sub_zero, mul_pow, sq_abs] at hsq
    change Q 0 ≤ Q t
    dsimp [Q]
    dsimp [c] at *
    nlinarith
  have hQ : HasDerivAt Q (-(2 * r * c)) 0 := by
    dsimp [Q]
    convert! ((((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (‖v‖ ^ 2 - c ^ 2)).sub
      ((hasDerivAt_id (0 : ℝ)).mul_const (2 * r * c))) using 1
    all_goals try with_reducible_and_instances rfl
    simp
  have h := hmin.hasDerivAt_eq_zero hQ
  change c = 0
  rcases mul_eq_zero.mp (by linarith : 2 * r * c = 0) with hzero | hzero
  · nlinarith
  · exact hzero

/-- A unit vector orthogonal to all tangent directions and pointing outwards
is the outward unit normal. -/
theorem eq_normal_of_unit_tangential_zero (hg : ‖g‖ = 1) (he : ‖e‖ = 1)
    (hge : 0 ≤ ⟪g, e⟫_ℝ) (htan : ∀ v : E, ⟪v, e⟫_ℝ = 0 → ⟪g, v⟫_ℝ = 0) :
    g = e := by
  have hproj : ⟪g - ⟪g, e⟫_ℝ • e, e⟫_ℝ = 0 := by
    simp [inner_sub_left, real_inner_smul_left, he]
  have ht := htan _ hproj
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hg] at ht
  have hone : ⟪g, e⟫_ℝ = 1 := by nlinarith
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have h := norm_sub_sq_real g e
  rw [hg, he, hone] at h
  nlinarith [norm_nonneg (g - e)]

/-- If all gradients along a sequence approaching the relative interior of
the facet are unit and have nonnegative normal component, they converge to the
outward unit normal. -/
theorem facet_gradient_tendsto_normal [FiniteDimensional ℝ E] {y G : ℕ → E}
    (hr : 0 < r) (he : ‖e‖ = 1)
    (hy : Tendsto y atTop (𝓝 p)) (hf : Tendsto (fun j ↦ f (y j)) atTop (𝓝 r))
    (hunit : ∀ j, ‖G j‖ = 1) (hout : ∀ j, 0 ≤ ⟪G j, e⟫_ℝ)
    (hsupp : ∀ j z, z ∈ C → f (y j) + ⟪G j, z - y j⟫_ℝ ≤ f z)
    (hfacet : ∀ v : E, ⟪v, e⟫_ℝ = 0 → ∀ᶠ t : ℝ in 𝓝 0, p + t • v ∈ C ∧
      f (p + t • v) = ‖(p + t • v) - (p + r • e)‖) :
    Tendsto G atTop (𝓝 e) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨g, hg, ms, hms, hlim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq
    (x := fun k ↦ G (ns k)) (fun k ↦ by simpa [Metric.mem_sphere] using hunit (ns k))
  have hge : 0 ≤ ⟪g, e⟫_ℝ := le_of_tendsto_of_tendsto' tendsto_const_nhds
    (hlim.inner tendsto_const_nhds) (fun k ↦ hout (ns (ms k)))
  have hs : ∀ z ∈ C, r + ⟪g, z - p⟫_ℝ ≤ f z := by
    intro z hz
    have hsub := hns.comp hms.tendsto_atTop
    exact le_of_tendsto_of_tendsto' ((hf.comp hsub).add
      (hlim.inner (tendsto_const_nhds.sub (hy.comp hsub)))) tendsto_const_nhds
      (fun k ↦ hsupp (ns (ms k)) z hz)
  have heq := eq_normal_of_unit_tangential_zero (by simpa [Metric.mem_sphere] using hg)
    he hge (fun v hv ↦ facet_tangential_inner_eq_zero hr he hs hv (hfacet v hv))
  exact ⟨ms, heq ▸ hlim⟩

/-- Equation (book-cross-distance), using the gradient information at the
outward differentiability points. Rademacher's theorem supplies the sequence,
and the strong convexity inequality is the CAT(0) squared-distance bound in
the Euclidean chart. -/
theorem facet_sq_distance_lower_bound [FiniteDimensional ℝ E]
    (hlip : LipschitzOnWith 1 f C) (hc : ConvexOn ℝ C f)
    (hcat : StrongConvexOn C 2 (fun z ↦ f z ^ 2))
    (hp : p ∈ interior C) (hr : 0 < r) (hfp : f p = r) (he : ‖e‖ = 1)
    (hout : ∀ y ∈ interior C, 0 < ⟪y - p, e⟫_ℝ → 0 < f y →
      DifferentiableAt ℝ f y → ‖gradient f y‖ = 1 ∧ 0 ≤ ⟪e, gradient f y⟫_ℝ)
    (hfacet : ∀ v : E, ⟪v, e⟫_ℝ = 0 → ∀ᶠ t : ℝ in 𝓝 0, p + t • v ∈ C ∧
      f (p + t • v) = ‖(p + t • v) - (p + r • e)‖)
    {z : E} (hz : z ∈ C) :
    r ^ 2 + 2 * r * ⟪e, z - p⟫_ℝ + ‖z - p‖ ^ 2 ≤ f z ^ 2 := by
  obtain ⟨y, hy, hyj⟩ := exists_differentiable_seq_above_facet hlip hp (hfp ▸ hr) he
  have hym j := interior_subset (hyj j).1
  have hd j := (hyj j).2.2.2.hasGradientAt
  have hf : Tendsto (fun j ↦ f (y j)) atTop (𝓝 r) := by
    rw [← hfp]
    exact (hlip.continuousOn _ (interior_subset hp)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hy, Eventually.of_forall hym⟩)
  have hgrad j := hout _ (hyj j).1 (hyj j).2.1 (hyj j).2.2.1 (hyj j).2.2.2
  apply sq_distance_support_of_tendsto_gradient hcat hym hd hy hf _ hz
  exact facet_gradient_tendsto_normal hr he hy hf (fun j ↦ (hgrad j).1)
    (fun j ↦ by simpa only [real_inner_comm (gradient f (y j)) e] using (hgrad j).2)
    (fun j _ h ↦ convex_support_of_hasGradientAt hc (hym j) (hd j) h) hfacet

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_FacetIntegral
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The cross-distance lower bound from the outward width increment

The limiting-gradient argument uses the normal-cone integral comparison
in the tangent model at the exterior differentiability points of the page.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Book MeasureTheory Filter Set
open scoped InnerProductSpace Topology

/-- The normal-cone comparison in the book theorem implies the squared lower
bound on the distance to a point of normal height `r` on the other page. -/
theorem facet_sq_distance_of_outward_integral
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace (LiftSphere E)] [BorelSpace (LiftSphere E)]
    (σ : Measure (LiftSphere E)) [IsFiniteMeasure σ] [σ.IsOpenPosMeasure]
    {C K : Set E} {f : E → ℝ} {p e : E} {r : ℝ}
    (hlip : LipschitzOnWith 1 f C) (hc : ConvexOn ℝ C f)
    (hcat : StrongConvexOn C 2 (fun z ↦ f z ^ 2))
    (hp : p ∈ interior C) (hr : 0 < r) (hfp : f p = r) (he : ‖e‖ = 1)
    (hK : IsCompact K) (hbelow : ∀ z ∈ K, ⟪e, z - p⟫_ℝ ≤ 0)
    (hcmp : ∀ y ∈ interior C, 0 < ⟪y - p, e⟫_ℝ → 0 < f y → DifferentiableAt ℝ f y →
      ∫ n in normalCone K y, outwardWeight e n ∂σ ≤
      ∫ n in normalCone K y ∩ {n | ⟪(n : Lift E), liftedDirection (gradient f y) (f y)⟫_ℝ ≤ 0},
        outwardWeight e n ∂σ)
    (hfacet : ∀ v : E, ⟪v, e⟫_ℝ = 0 → ∀ᶠ t : ℝ in 𝓝 0, p + t • v ∈ C ∧
      f (p + t • v) = ‖(p + t • v) - (p + r • e)‖)
    {z : E} (hz : z ∈ C) :
    r ^ 2 + 2 * r * ⟪e, z - p⟫_ℝ + ‖z - p‖ ^ 2 ≤ f z ^ 2 := by
  apply facet_sq_distance_lower_bound hlip hc hcat hp hr hfp he _ hfacet hz
  intro y hy hout hpos hd
  have hg : ‖gradient f y‖ ≤ 1 := by
    simpa [gradient] using norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp hy) hlip
  refine unit_gradient_of_outward_integral σ hK he hpos hg (fun w hw ↦ ?_)
    (hcmp y hy hout hpos hd)
  rw [real_inner_comm e (y - p), inner_sub_right] at hout
  have h := hbelow w hw
  rw [inner_sub_right] at h ⊢
  linarith

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_FacetChart
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cross distances in the doubled Euclidean cubes

The normal-cone comparison is needed only at interior differentiability
points above the facet, for feet in the relative interior and positive
heights. The lower bound then extends to the entire closed slab.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open SharpIntegralFillings Book MeasureTheory Filter Set
open scoped InnerProductSpace Topology

section

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
variable [MeasurableSpace (LiftSphere (EuclideanSpace ℝ ι))] [BorelSpace (LiftSphere (EuclideanSpace ℝ ι))]

variable (σ : Measure (LiftSphere (EuclideanSpace ℝ ι))) [IsFiniteMeasure σ] [σ.IsOpenPosMeasure]
    {b c : (EuclideanSpace ℝ ι) → X} {i : ι}

private theorem chart_lower_at_interior_foot (hX : IsCAT0 X)
    (hb : ∀ u ∈ coordinateCube ι 2, ∀ v ∈ coordinateCube ι 2, dist (b u) (b v) = dist u v)
    (hc : ∀ u ∈ coordinateCube ι 2, ∀ v ∈ coordinateCube ι 2, dist (c u) (c v) = dist u v)
    (hbc : (coordinateCube ι 1).EqOn b c) {p : (EuclideanSpace ℝ ι)} (hp : p ∈ upperUnitCubeFacet i)
    (hint : ∀ j, j ≠ i → p j ∈ Ioo (-1 : ℝ) 1) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    (hcmp : FacetOutwardComparison σ i (fun w ↦ dist (c w) (b (p + r • EuclideanSpace.single i 1))))
    {z : (EuclideanSpace ℝ ι)} (hz : z ∈ coordinateCube ι 2) :
    r ^ 2 + 2 * r * ⟪EuclideanSpace.single i 1, z - p⟫_ℝ + ‖z - p‖ ^ 2 ≤
      dist (c z) (b (p + r • EuclideanSpace.single i 1)) ^ 2 := by
  let e := EuclideanSpace.single i (1 : ℝ)
  let x := b (p + r • e)
  have hip : p ∈ interior (coordinateCube ι 2) := coordinateCube_one_subset_interior_two hp.1
  have hsub : coordinateCube ι 1 ⊆ coordinateCube ι 2 :=
    coordinateCube_one_subset_interior_two.trans interior_subset
  have ht := outward_tip_mem_coordinateCube_two hp (r := r) ⟨hr.le, hr₁⟩
  have he : ‖e‖ = 1 := by simp [e]
  have hface (w : (EuclideanSpace ℝ ι)) (hw : w ∈ upperUnitCubeFacet i) :
      dist (c w) x = ‖w - (p + r • e)‖ := by
    rw [← hbc hw.1, show x = b (p + r • e) from rfl, hb _ (hsub hw.1) _ ht, dist_eq_norm]
  have hfp : dist (c p) x = r := by
    rw [hface p hp, sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg, norm_smul, he,
      Real.norm_eq_abs, abs_of_pos hr, mul_one]
  have hcv := convex_coordinateCube (ι := ι) (by norm_num : 0 ≤ (2 : ℝ))
  apply facet_sq_distance_of_outward_integral σ (patch_lipschitzOn_dist hc x)
    (cat0_patch_convexOn_dist hX hcv hc x) (cat0_patch_strongConvexOn_dist_sq hX hcv hc x)
    hip hr hfp he (isCompact_coordinateCube 1) _ _ (eventually_tangent_line_facet_distance
      hsub hp.2 hint hface) hz
  · intro w hw
    simpa [e, EuclideanSpace.inner_single_left, PiLp.sub_apply, hp.2] using
      sub_nonpos.mpr (hw i).2
  · intro y hy hout hpos hd
    apply hcmp y hy _ hpos hd
    simpa [e, EuclideanSpace.inner_single_right, PiLp.sub_apply, hp.2] using hout

/-- Equation (book-cross-distance) for two doubled charts in a CAT(0) space
agreeing on the inner cube. The comparison of normal-cone integrals is required
only for positive heights and relative interior feet. -/
theorem chart_sq_cross_distance_lower_bound (hX : IsCAT0 X)
    (hb : ∀ u ∈ coordinateCube ι 2, ∀ v ∈ coordinateCube ι 2, dist (b u) (b v) = dist u v)
    (hc : ∀ u ∈ coordinateCube ι 2, ∀ v ∈ coordinateCube ι 2, dist (c u) (c v) = dist u v)
    (hbc : (coordinateCube ι 1).EqOn b c)
    (hcmp : ∀ p ∈ upperUnitCubeFacet i, (∀ j, j ≠ i → p j ∈ Ioo (-1 : ℝ) 1) →
      ∀ r ∈ Ioc (0 : ℝ) 1, FacetOutwardComparison σ i
        (fun w ↦ dist (c w) (b (p + r • EuclideanSpace.single i 1))))
    {p : (EuclideanSpace ℝ ι)} (hp : p ∈ upperUnitCubeFacet i) {r : ℝ} (hr : r ∈ Icc 0 1)
    {z : (EuclideanSpace ℝ ι)} (hz : z ∈ coordinateCube ι 2) :
    r ^ 2 + 2 * r * ⟪EuclideanSpace.single i 1, z - p⟫_ℝ + ‖z - p‖ ^ 2 ≤
      dist (c z) (b (p + r • EuclideanSpace.single i 1)) ^ 2 := by
  rcases hr.1.eq_or_lt with hzero | hpos
  · subst r
    simp [hbc hp.1, hc _ hz _ (interior_subset (coordinateCube_one_subset_interior_two hp.1)),
      dist_eq_norm]
  let e := EuclideanSpace.single i (1 : ℝ)
  obtain ⟨u, hu, hui⟩ := exists_seq_in_facet_relative_interior hp
  have hbLip : LipschitzOnWith 1 b (coordinateCube ι 2) :=
    lipschitzOnWith_iff_dist_le_mul.mpr (fun _ hx _ hy ↦ by simp [hb _ hx _ hy])
  have htip : Tendsto (fun n ↦ b (u n + r • e)) atTop (𝓝 (b (p + r • e))) := by
    apply (hbLip.continuousOn _ (outward_tip_mem_coordinateCube_two hp hr)).tendsto.comp
    exact tendsto_nhdsWithin_iff.mpr ⟨hu.add tendsto_const_nhds, Eventually.of_forall
      (fun n ↦ outward_tip_mem_coordinateCube_two (hui n).1 hr)⟩
  have hzsub : Tendsto (fun n ↦ z - u n) atTop (𝓝 (z - p)) := tendsto_const_nhds.sub hu
  exact le_of_tendsto_of_tendsto' ((tendsto_const_nhds.add
    (tendsto_const_nhds.mul (tendsto_const_nhds.inner hzsub))).add (hzsub.norm.pow 2))
    ((tendsto_const_nhds.dist htip).pow 2)
    (fun n ↦ chart_lower_at_interior_foot σ hX hb hc hbc (hui n).1 (hui n).2 hpos hr.2
      (hcmp _ (hui n).1 (hui n).2 _ ⟨hpos, hr.2⟩) hz)

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_CrossDistance
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Distances across the two outward slabs

The reflected path gives an upper bound from the two page metrics. The
squared-distance support inequality on the other page makes it an equality.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set
open scoped RealInnerProductSpace

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [PseudoMetricSpace X]

private theorem dist_normal_translate {p q e : E} {r : ℝ} (he : ‖e‖ = 1)
    (hperp : ⟪p, e⟫ = ⟪q, e⟫) :
    dist (p + r • e) q ^ 2 = dist p q ^ 2 + r ^ 2 := by
  simp only [dist_eq_norm, show p + r • e - q = (p - q) + r • e by abel,
    norm_add_sq_real, real_inner_smul_right, inner_sub_left, hperp, sub_self, mul_zero, add_zero,
    norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs]

/-- If the two charts are isometric over the facet and the squared-distance
support inequality holds at the foot of the first tip, then the cross distance
is exactly the reflected Euclidean distance. -/
theorem chart_sq_cross_distance {F C : Set E} {p q e : E} {r s : ℝ} (he : ‖e‖ = 1)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hF : Convex ℝ F) (hp : p ∈ F) (hq : q ∈ F)
    (hplane : ∀ z ∈ F, ⟪z, e⟫ = ⟪p, e⟫)
    (hFC : F ⊆ C) (hx : p + r • e ∈ C) (hy : q + s • e ∈ C)
    {b c : E → X} (hb : ∀ x ∈ C, ∀ y ∈ C, dist (b x) (b y) = dist x y)
    (hc : ∀ x ∈ C, ∀ y ∈ C, dist (c x) (c y) = dist x y)
    (hbc : F.EqOn b c)
    (hlower : r ^ 2 + 2 * r * ⟪e, (q + s • e) - p⟫ + ‖(q + s • e) - p‖ ^ 2 ≤
      dist (c (q + s • e)) (b (p + r • e)) ^ 2) :
    dist (b (p + r • e)) (c (q + s • e)) ^ 2 = dist p q ^ 2 + (r + s) ^ 2 := by
  have hseg := hF.segment_subset hp hq
  have hbz (z) (hz : z ∈ segment ℝ p q) :
      dist (b (p + r • e)) (c z) = Real.sqrt (dist p z ^ 2 + r ^ 2) := by
    rw [← hbc (hseg hz), hb _ hx _ (hFC (hseg hz)), ← dist_normal_translate he (hplane z (hseg hz)).symm,
      Real.sqrt_sq dist_nonneg]
  have hcz (z) (hz : z ∈ segment ℝ p q) :
      dist (c z) (c (q + s • e)) = Real.sqrt (dist z q ^ 2 + s ^ 2) := by
    rw [dist_comm (c z), hc _ hy _ (hFC (hseg hz)), dist_comm z q,
      ← dist_normal_translate he ((hplane q hq).trans (hplane z (hseg hz)).symm),
      Real.sqrt_sq dist_nonneg]
  have hu := dist_le_reflected_path hr hs c hbz hcz
  have hU := (Real.le_sqrt dist_nonneg (by positivity)).mp hu
  have hi : ⟪e, (q + s • e) - p⟫ = s := by
    rw [real_inner_comm, inner_sub_left, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he, hplane q hq]
    ring
  have hd : ‖(q + s • e) - p‖ ^ 2 = dist p q ^ 2 + s ^ 2 := by
    rw [← dist_eq_norm, dist_comm p q]
    exact dist_normal_translate he (hplane q hq)
  rw [hi, hd, dist_comm (c _)] at hlower
  linarith only [hU, hlower, show (r + s) ^ 2 = r ^ 2 + 2 * r * s + s ^ 2 by ring]

open Book MeasureTheory

/-- Exact cross distances of the outward slabs in the doubled coordinate cubes,
from the outward-increment integral at the relative interior feet. -/
theorem doubled_cube_cross_distance {ι X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
    [MeasurableSpace (LiftSphere (EuclideanSpace ℝ ι))] [BorelSpace (LiftSphere (EuclideanSpace ℝ ι))]
    (σ : Measure (LiftSphere (EuclideanSpace ℝ ι))) [IsFiniteMeasure σ] [σ.IsOpenPosMeasure]
    (hX : SharpIntegralFillings.IsCAT0 X) {b c : EuclideanSpace ℝ ι → X} {i : ι}
    (hb : ∀ u ∈ coordinateCube ι 2, ∀ v ∈ coordinateCube ι 2, dist (b u) (b v) = dist u v)
    (hc : ∀ u ∈ coordinateCube ι 2, ∀ v ∈ coordinateCube ι 2, dist (c u) (c v) = dist u v)
    (hbc : (coordinateCube ι 1).EqOn b c)
    (hcmp : ∀ p ∈ upperUnitCubeFacet i, (∀ j, j ≠ i → p j ∈ Ioo (-1 : ℝ) 1) →
      ∀ r ∈ Ioc (0 : ℝ) 1, FacetOutwardComparison σ i
        (fun w ↦ dist (c w) (b (p + r • EuclideanSpace.single i 1))))
    {p q : EuclideanSpace ℝ ι} (hp : p ∈ upperUnitCubeFacet i) (hq : q ∈ upperUnitCubeFacet i)
    {r s : ℝ} (hr : r ∈ Icc 0 1) (hs : s ∈ Icc 0 1) :
    dist (b (p + r • EuclideanSpace.single i 1)) (c (q + s • EuclideanSpace.single i 1)) ^ 2 =
      dist p q ^ 2 + (r + s) ^ 2 := by
  have hF : Convex ℝ (upperUnitCubeFacet i) := by
    intro u hu v hv a a₁ ha ha₁ hsum
    refine ⟨(convex_coordinateCube (ι := ι) (zero_le_one : (0 : ℝ) ≤ 1)) hu.1 hv.1 ha ha₁ hsum,
      ?_⟩
    simpa [PiLp.add_apply, PiLp.smul_apply, hu.2, hv.2] using hsum
  have hsub : upperUnitCubeFacet i ⊆ coordinateCube ι 2 := fun _ hz ↦
    interior_subset (coordinateCube_one_subset_interior_two hz.1)
  apply chart_sq_cross_distance (by simp) hr.1 hs.1 hF hp hq _ hsub
    (outward_tip_mem_coordinateCube_two hp hr) (outward_tip_mem_coordinateCube_two hq hs) hb hc
    (fun _ hz ↦ hbc hz.1)
  · exact chart_sq_cross_distance_lower_bound σ hX hb hc hbc hcmp hp hr
      (outward_tip_mem_coordinateCube_two hq hs)
  · intro z hz
    simp [EuclideanSpace.inner_single_right, hz.2, hp.2]

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_BookConstruction
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A three-page Euclidean book from doubled cubes

The normal-cone integral comparison gives the reflected distance between the
outward slabs. Together with the common inward slab this realizes a bounded
book. Magnifying about its spine gives an entire Euclidean book in a pointed
ultralimit.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Book Filter MeasureTheory Set

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]

variable [MeasurableSpace (LiftSphere (EuclideanSpace ℝ (Option ι)))]
    [BorelSpace (LiftSphere (EuclideanSpace ℝ (Option ι)))]
    (σ : Measure (LiftSphere (EuclideanSpace ℝ (Option ι)))) [IsFiniteMeasure σ] [σ.IsOpenPosMeasure]
    (hX : SharpIntegralFillings.IsCAT0 X) {b c : EuclideanSpace ℝ (Option ι) → X}
    (hb : ∀ u ∈ coordinateCube _ 2, ∀ v ∈ coordinateCube _ 2, dist (b u) (b v) = dist u v)
    (hc : ∀ u ∈ coordinateCube _ 2, ∀ v ∈ coordinateCube _ 2, dist (c u) (c v) = dist u v)
    (hbc : (coordinateCube _ 1).EqOn b c)
    (hcmp : ∀ p ∈ upperUnitCubeFacet (none : Option ι),
      (∀ j, j ≠ none → p j ∈ Ioo (-1 : ℝ) 1) → ∀ r ∈ Ioc (0 : ℝ) 1,
        FacetOutwardComparison σ none (fun w ↦ dist (c w) (b (p + r • EuclideanSpace.single none 1))))

include σ hX hb hc hbc hcmp

/-- Two doubled cube charts in a CAT(0) space with the manuscript's
normal-cone comparison contain the bounded three-page book over the unit
spine ball. -/
theorem exists_boundedBook_of_outward_comparison :
    ∃ f : boundedBook (EuclideanSpace ℝ ι) → X, Isometry f := by
  apply exists_isometry_boundedBook_of_cross_distances hb hc hbc
  intro p q hp hq r s hr hs
  exact doubled_cube_cross_distance σ hX hb hc hbc hcmp hp hq hr hs

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_BookIndependence
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Independence across the two doubled cubes

This is the finite-set argument in equation `eq:book-independence`. A
diagonal price is defined on nonempty finite sets. The overlap of the
two pages contains the corners of the common inner cube.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {α : Type*} [DecidableEq α] {δ : Finset α → ℝ}

/-- In both larger cubes, adjoining the inner corners and finitely many points
of the cube to its outer corners has price at most `2D`. The inner corners have price
`D`, and all corners together have price at least `3D`. These corner prices imply the
book independence equation for the finite sets `L` and `N`. -/
theorem book_independence_of_corner_bounds (hs : IntersectingSubmodular δ)
    (hm : ∀ ⦃S T⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (K B C L N : Finset α) (hK : K.Nonempty) (D : ℝ)
    (hinner : δ K = D) (hleft : δ (K ∪ L ∪ B) ≤ 2 * D)
    (hright : δ (K ∪ N ∪ C) ≤ 2 * D) (hboth : 3 * D ≤ δ (K ∪ B ∪ C)) :
    δ (K ∪ L ∪ N) = δ (K ∪ L) + δ (K ∪ N) - δ K := by
  have hL := intersectingSubmodular_union_increment hs hm hK
    (Finset.subset_union_left (s₁ := K) (s₂ := L)) N
  have hB := intersectingSubmodular_union_increment hs hm
    (hK.mono (Finset.subset_union_left (s₂ := L)))
    (Finset.subset_union_left (s₁ := K ∪ L) (s₂ := N)) B
  have hNC : K ∪ N ⊆ K ∪ L ∪ N ∪ B := by
    apply Finset.union_subset
    · exact Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
    · exact Finset.subset_union_right.trans Finset.subset_union_left
  have hC := intersectingSubmodular_union_increment hs hm
    (hK.mono (Finset.subset_union_left (s₂ := N))) hNC C
  have hcover : K ∪ B ∪ C ⊆ K ∪ L ∪ N ∪ B ∪ C := by
    exact Finset.union_subset_union_left
      (Finset.union_subset_union_left
        (Finset.subset_union_left.trans Finset.subset_union_left))
  have lower := hm (hK.mono (Finset.subset_union_left.trans Finset.subset_union_left)) hcover
  linarith

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_MinkowskiSupport
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Support functions of Minkowski sums and continuity of Gaussian mean width -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory Metric Filter
open scoped RealInnerProductSpace Pointwise Classical

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Support functions add under Minkowski addition of finite configurations. -/
theorem support_add (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) (u : E) :
    support (S + T) (hS.add hT) u = support S hS u + support T hT u := by
  unfold support
  apply le_antisymm
  · apply Finset.sup'_le
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    rw [inner_add_right]
    exact add_le_add (S.le_sup' (fun v ↦ ⟪u, v⟫) hx) (T.le_sup' (fun v ↦ ⟪u, v⟫) hy)
  · obtain ⟨x, hx, ex⟩ := Finset.exists_mem_eq_sup' hS (fun v ↦ ⟪u, v⟫)
    obtain ⟨y, hy, ey⟩ := Finset.exists_mem_eq_sup' hT (fun v ↦ ⟪u, v⟫)
    rw [ex, ey, ← inner_add_right]
    exact (S + T).le_sup' (fun v ↦ ⟪u, v⟫) (Finset.add_mem_add hx hy)

theorem sphereSupport_add (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) :
    sphereSupport (S + T) (hS.add hT) = sphereSupport S hS + sphereSupport T hT := by
  ext u
  exact support_add S T hS hT u

theorem sphereSupport_zero : sphereSupport ({0} : Finset E) (Finset.singleton_nonempty _) = 0 := by
  ext u
  simp [sphereSupport, support]

theorem support_smul_direction (S : Finset E) (hS : S.Nonempty) (u : E) {a : ℝ} (ha : 0 ≤ a) :
    support S hS (a • u) = a * support S hS u := by
  unfold support
  simpa only [real_inner_smul_left, Function.comp_def] using
    (Finset.apply_sup'_eq_sup'_comp hS (a * ·)
      (fun b c ↦ mul_max_of_nonneg b c ha) (f := fun x ↦ ⟪u, x⟫)).symm

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem meanWidth_add (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) :
    meanWidth (S + T) (hS.add hT) = meanWidth S hS + meanWidth T hT := by
  simp only [meanWidth, support_add S T hS hT, integral_add (integrable_support S hS) (integrable_support T hT),
    mul_add]

/-- Uniform error on unit directions bounds the error in Gaussian mean width. -/
theorem abs_meanWidth_sub_le (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) {ε : ℝ}
    (hclose : ∀ u ∈ sphere (0 : E) 1, |support S hS u - support T hT u| ≤ ε) :
    |meanWidth S hS - meanWidth T hT| ≤
      (Real.sqrt (2 * Real.pi) * ∫ u : E, ‖u‖ ∂stdGaussian E) * ε := by
  have pointwise (u : E) : |support S hS u - support T hT u| ≤ ε * ‖u‖ := by
    by_cases hu : u = 0
    · simp [hu, support]
    let w := NormedSpace.normalize u
    have hw : w ∈ sphere (0 : E) 1 := by simp [w, NormedSpace.norm_normalize hu]
    have heq : ‖u‖ • w = u := NormedSpace.norm_smul_normalize u
    calc
      _ = ‖u‖ * |support S hS w - support T hT w| := by
        conv_lhs => rw [← heq]
        rw [support_smul_direction _ _ _ (norm_nonneg u), support_smul_direction _ _ _ (norm_nonneg u),
          ← mul_sub, abs_mul, abs_norm]
      _ ≤ ε * ‖u‖ := (mul_le_mul_of_nonneg_left (hclose w hw) (norm_nonneg u)).trans_eq (mul_comm _ _)
  have integralBound := norm_integral_le_of_norm_le
    (f := fun u ↦ support S hS u - support T hT u)
    ((IsGaussian.integrable_fun_id (μ := stdGaussian E)).norm.const_mul ε)
    (Eventually.of_forall pointwise)
  simp only [Real.norm_eq_abs, integral_const_mul] at integralBound
  rw [meanWidth, meanWidth, ← mul_sub, ← integral_sub (integrable_support S hS) (integrable_support T hT),
    abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left integralBound (Real.sqrt_nonneg _)).trans_eq (by ring)

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_BookCubePrices
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_aux _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_left _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_right
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Diagonal independence for the finite sites of two doubled cubes

The flat law on each doubled cube determines its diagonal price even after
inner corners and arbitrary sites of the cube have been adjoined. Together
with the joint corner price these facts imply equation `eq:book-independence`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Set
open scoped RealInnerProductSpace Classical

section

variable {ι : Type*} [Fintype ι]

theorem meanWidth_doubled_cube_corners :
    meanWidth (coordinateCubeCorners ι 2) (coordinateCubeCorners_nonempty ι 2) =
      2 * innerCubeWidth ι := by
  simp only [doubled_cube_corners, innerCubeWidth]
  convert! (meanWidth_smul (coordinateCubeCorners ι 1) (coordinateCubeCorners_nonempty ι 1)
      (show (0 : ℝ) ≤ 2 by norm_num)) using 1
  all_goals try with_reducible_and_instances rfl
  congr! 3

variable {X : Type*} [DecidableEq X] {δ : Finset X → ℝ}

/-- In the two doubled cube charts, the flat law and the joint price on the
outer corners imply independence for all finite choices of sites. -/
theorem doubled_cube_diagonal_independence (hs : IntersectingSubmodular δ)
    (hm : ∀ ⦃S T⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (f g : EuclideanSpace ℝ ι → X) (hcharts : (coordinateCube ι 1).EqOn f g)
    (hf : ∀ (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty),
      (S : Set _) ⊆ coordinateCube ι 2 → δ (S.image f) = meanWidth S hS)
    (hg : ∀ (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty),
      (S : Set _) ⊆ coordinateCube ι 2 → δ (S.image g) = meanWidth S hS)
    (hboth : δ ((coordinateCubeCorners ι 2).image f ∪ (coordinateCubeCorners ι 2).image g) =
      3 * innerCubeWidth ι)
    (L N : Finset (EuclideanSpace ℝ ι))
    (hL : (L : Set _) ⊆ coordinateCube ι 2) (hN : (N : Set _) ⊆ coordinateCube ι 2) :
    let K := (coordinateCubeCorners ι 1).image f
    δ (K ∪ L.image f ∪ N.image g) = δ (K ∪ L.image f) + δ (K ∪ N.image g) - δ K := by
  let V := coordinateCubeCorners ι 1
  let W := coordinateCubeCorners ι 2
  have hV := coordinateCubeCorners_nonempty ι 1
  have hW := coordinateCubeCorners_nonempty ι 2
  have hsmall : (V : Set _) ⊆ coordinateCube ι 1 := by
    rw [← convexHull_coordinateCubeCorners (zero_le_one' ℝ)]
    exact subset_convexHull _ _
  have hsmall' : (V : Set _) ⊆ coordinateCube ι 2 :=
    hsmall.trans (coordinateCube_one_subset_interior_two.trans interior_subset)
  have hlarge : (W : Set _) ⊆ coordinateCube ι 2 := by
    rw [← convexHull_coordinateCubeCorners (by norm_num : (0 : ℝ) ≤ 2)]
    exact subset_convexHull _ _
  have hside (k : EuclideanSpace ℝ ι → X) (hk : ∀ (S : Finset (EuclideanSpace ℝ ι))
      (hS : S.Nonempty), (S : Set _) ⊆ coordinateCube ι 2 → δ (S.image k) = meanWidth S hS)
      (T : Finset (EuclideanSpace ℝ ι)) (hT : (T : Set _) ⊆ coordinateCube ι 2) :
      δ (V.image k ∪ T.image k ∪ W.image k) = 2 * innerCubeWidth ι := by
    have hVT : (↑(V ∪ T) : Set _) ⊆ coordinateCube ι 2 := by
      simpa only [Finset.coe_union] using Set.union_subset hsmall' hT
    have hVT' : (↑(V ∪ T) : Set _) ⊆ convexHull ℝ (W : Set (EuclideanSpace ℝ ι)) := by
      simpa only [W, convexHull_coordinateCubeCorners (by norm_num : (0 : ℝ) ≤ 2)] using hVT
    have h := hk (W ∪ (V ∪ T)) (hW.mono Finset.subset_union_left)
      (by simpa only [Finset.coe_union] using Set.union_subset hlarge hVT)
    simp only [Finset.image_union] at h
    rw [Finset.union_comm (W.image k)] at h
    apply h.trans
    convert! (meanWidth_union_of_subset_convexHull hW hVT').trans meanWidth_doubled_cube_corners using 1
    all_goals try with_reducible_and_instances rfl
    congr! 3
  have hK : V.image f = V.image g := Finset.image_congr (fun x hx ↦ hcharts (hsmall hx))
  apply book_independence_of_corner_bounds hs hm (V.image f) (W.image f) (W.image g)
    (L.image f) (N.image g) (hV.image f) (innerCubeWidth ι)
  · exact hf V hV hsmall'
  · exact (hside f hf L hL).le
  · rw [hK]
    exact (hside g hg N hN).le
  · rw [← hboth]
    apply hm ((hW.image f).mono Finset.subset_union_left)
    exact Finset.union_subset_union_left Finset.subset_union_right

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_BookCornerIncrement
attribute [-instance] _root_.OAI.HyperbolicObstruction.TangentRay.instPseudoMetricSpace _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_aux _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_left _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_right
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Diagonal price increments in the doubled cubes

Over any finite set in the second doubled cube containing the inner corners,
a fixed point of the first chart contributes precisely its increment over
the corners alone. Adjoining a point between two occupied sites has zero
increment.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set
open scoped Classical

variable {ι X : Type*} [Fintype ι] {δ : Finset X → ℝ}

/-- The corner independence equation gives a single additive increment for
adjoining the opposite tip to every finite configuration over the corners. -/
theorem opposite_tip_price_of_corner_prices (hs : IntersectingSubmodular δ)
    (hm : ∀ ⦃S T⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (b c : EuclideanSpace ℝ ι → X) (hbc : (coordinateCube ι 1).EqOn b c)
    (hb : ∀ (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty),
      (S : Set _) ⊆ coordinateCube ι 2 → δ (S.image b) = meanWidth S hS)
    (hc : ∀ (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty),
      (S : Set _) ⊆ coordinateCube ι 2 → δ (S.image c) = meanWidth S hS)
    (hboth : δ ((coordinateCubeCorners ι 2).image b ∪ (coordinateCubeCorners ι 2).image c) =
      3 * innerCubeWidth ι)
    {z : EuclideanSpace ℝ ι} (hz : z ∈ coordinateCube ι 2)
    {T : Finset (EuclideanSpace ℝ ι)} (hCT : coordinateCubeCorners ι 1 ⊆ T)
    (hT : (T : Set _) ⊆ coordinateCube ι 2) :
    let C := (coordinateCubeCorners ι 1).image b
    δ (insert (b z) (T.image c)) = δ (T.image c) + (δ (insert (b z) C) - δ C) := by
  let C := (coordinateCubeCorners ι 1).image b
  have hcorners : (↑(coordinateCubeCorners ι 1) : Set _) ⊆ coordinateCube ι 1 := by
    rw [← convexHull_coordinateCubeCorners (zero_le_one' ℝ)]
    exact subset_convexHull _ _
  have hsub : C ⊆ T.image c := by
    have heq : C = (coordinateCubeCorners ι 1).image c :=
      Finset.image_congr (fun x hx ↦ hbc (hcorners hx))
    exact heq ▸ Finset.image_subset_image hCT
  have h := doubled_cube_diagonal_independence hs hm b c hbc hb hc hboth {z} T
    (by simpa using hz) hT
  change δ (C ∪ ({z} : Finset _).image b ∪ T.image c) =
    δ (C ∪ ({z} : Finset _).image b) + δ (C ∪ T.image c) - δ C at h
  simp only [Finset.image_singleton, Finset.union_singleton, Finset.insert_union,
    Finset.union_eq_right.mpr hsub] at h
  dsimp only
  linarith

/-- A point between two occupied sites has zero marginal price. The two wire
prices sum to the wire price between the endpoints, so submodularity leaves
no room for a price increase. -/
theorem price_insert_of_dist_add [PseudoMetricSpace X] (hs : IntersectingSubmodular δ)
    (hm : ∀ ⦃S T⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hp : ∀ u v : X, δ {u, v} = dist u v)
    (T : Finset X) {u v z : X} (hu : u ∈ T) (hv : v ∈ T)
    (hz : dist u z + dist z v = dist u v) :
    δ (insert z T) = δ T := by
  by_cases h : z ∈ T
  · simp [h]
  have he : ({u, v} : Finset X) ⊆ T := Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)
  have hn : ({u, v} : Finset X).Nonempty := Finset.insert_nonempty ..
  have hi : ({z} : Finset X) ⊆ {u, z} ∩ {z, v} := by simp
  have hsub := hs ((Finset.singleton_nonempty z).mono hi)
  have h0 : δ {z} = 0 := by simpa using hp z z
  have hunion : ({u, z} : Finset X) ∪ {z, v} = insert z {u, v} := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [hunion, hp, hp, hz, ← hp u v] at hsub
  have hin := intersectingSubmodular_iff_diminishingIncrements.mp hs hn he h
  have hnonneg := hm (Finset.singleton_nonempty z) hi
  rw [h0] at hnonneg
  exact le_antisymm (by linarith) (hm ⟨u, hu⟩ (Finset.subset_insert ..))

/-- In a CAT(0) space, contracting an occupied site toward another occupied
site creates a point with zero marginal price. -/
theorem price_insert_catZero_segment [MetricSpace X] (hX : HyperbolicObstruction.CATZero X)
    (hs : IntersectingSubmodular δ) (hm : ∀ ⦃S T⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hp : ∀ u v : X, δ {u, v} = dist u v) (T : Finset X) (u v : X)
    (hu : u ∈ T) (hv : v ∈ T) (t : ℝ) (ht : t ∈ Icc 0 1) :
    δ (insert (HyperbolicObstruction.CATZero.segment hX u v t) T) = δ T := by
  apply price_insert_of_dist_add hs hm hp _ hu hv
  rw [HyperbolicObstruction.CATZero.segment_left hX _ _ ht,
    HyperbolicObstruction.CATZero.segment_right hX _ _ ht]
  ring

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_BookFlat
attribute [-instance] _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Distances to the base of the Euclidean tangent hull

If an apex has the distances of a Euclidean model point to an entire flat in
a CAT(0) space, the same is true along every ruling from the apex to the flat.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set SharpIntegralFillings
open scoped RealInnerProductSpace

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace X]

/-- The squared distance to a point along an affine segment in a real inner product space. -/
theorem euclidean_dist_lineMap_sq (a v w : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (AffineMap.lineMap a v t) w ^ 2 =
      (1 - t) * dist a w ^ 2 + t * dist v w ^ 2 - t * (1 - t) * dist a v ^ 2 := by
  simp only [dist_eq_norm, AffineMap.lineMap_apply_module]
  rw [show (1 - t) • a + t • v - w = (1 - t) • (a - w) + t • (v - w) by module,
    show a - v = (a - w) - (v - w) by abel, norm_add_sq_real, norm_sub_sq_real (a - w),
    norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_of_nonneg (sub_nonneg.mpr ht.2), Real.norm_of_nonneg ht.1]
  ring

/-- For an isometrically embedded entire flat and an apex with the Euclidean
squared distances to that flat, every point on an apex-to-base segment has the
Euclidean squared distances to the flat. The model apex has foot `a` and altitude `H`. -/
theorem cat0_segment_dist_flat_sq (hX : IsCAT0 X) {g : E → X} (hg : Isometry g)
    {b P : X} {a v : E} {H t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hb : ∀ w, dist b (g w) ^ 2 = dist a w ^ 2 + H ^ 2)
    (hPb : dist b P = t * dist b (g v)) (hPv : dist (g v) P = (1 - t) * dist b (g v))
    (w : E) : dist P (g w) ^ 2 = dist (AffineMap.lineMap a v t) w ^ 2 + ((1 - t) * H) ^ 2 := by
  obtain ⟨γ, _, hγ⟩ := hX.exists_squared_distance_convex
  have hP := cat0_eq_fraction_point hγ ht hPb hPv
  let c := AffineMap.lineMap a v t
  let F := fun z ↦ dist (g z) P ^ 2 - ‖z - c‖ ^ 2
  have major (z : E) : F z ≤ ((1 - t) * H) ^ 2 := by
    have h := hγ b (g v) (g z) t ht
    rw [hP, hb z, hb v, hg.dist_eq] at h
    dsimp only [F, c]
    rw [← dist_eq_norm, dist_comm z, euclidean_dist_lineMap_sq _ _ _ ht, dist_comm (g z) P]
    linarith
  have touch : F v = ((1 - t) * H) ^ 2 := by
    dsimp only [F, c]
    rw [hPv, mul_pow, hb v, ← dist_eq_norm, dist_right_lineMap,
      Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    ring
  have hc : ConvexOn ℝ univ F := convexOn_sq_distance_sub_norm_sq
    (cat0_patch_strongConvexOn_dist_sq hX (convex_univ) (fun x _ y _ ↦ hg.dist_eq x y) P) c
  have lower : ((1 - t) * H) ^ 2 ≤ F w := by
    let z := v + (v - w)
    have hm := hc.2 (mem_univ w) (mem_univ z) (show 0 ≤ (1 / 2 : ℝ) by norm_num)
      (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num)
    have hv : (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • z = v := by dsimp only [z]; module
    rw [hv, touch] at hm
    simp only [smul_eq_mul] at hm
    linarith [major z]
  have heq := le_antisymm (major w) lower
  dsimp only [F, c] at heq
  rw [← dist_eq_norm, dist_comm w, dist_comm (g w) P] at heq
  linarith

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_FlatHullDistance
attribute [-instance] _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Determining distances above a Euclidean hyperplane

If distances to every point of a flat agree with those in a Euclidean
half-space, the triangle inequality gives the Euclidean lower bound between
any two points on its upper side. This gives the lower metric estimate for
the filled hull of the flat and the tangent point in the book construction.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace X]

private theorem norm_sub_extension (u v : E) {t : ℝ} (ht : 0 ≤ t) :
    ‖u - (v + t • (v - u))‖ = (1 + t) * ‖u - v‖ ∧
    ‖v - (v + t • (v - u))‖ = t * ‖u - v‖ := by
  rw [show u - (v + t • (v - u)) = (1 + t) • (u - v) by module,
    show v - (v + t • (v - u)) = t • (u - v) by module]
  simp [norm_smul, abs_of_nonneg ht, abs_of_nonneg (show 0 ≤ 1 + t by linarith)]

private theorem sqrt_sq_dilate (c d h : ℝ) (hc : 0 ≤ c) :
    Real.sqrt ((c * d) ^ 2 + (c * h) ^ 2) = c * Real.sqrt (d ^ 2 + h ^ 2) := by
  rw [show (c * d) ^ 2 + (c * h) ^ 2 = c ^ 2 * (d ^ 2 + h ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]

private theorem upper_flat_dist_le_of_lt (flat : E → X) {x y : X} {u v : E}
    {a b : ℝ} (hb : 0 ≤ b) (hba : b < a)
    (hx : ∀ w, dist x (flat w) = Real.sqrt (‖u - w‖ ^ 2 + a ^ 2))
    (hy : ∀ w, dist y (flat w) = Real.sqrt (‖v - w‖ ^ 2 + b ^ 2)) :
    Real.sqrt (‖u - v‖ ^ 2 + (a - b) ^ 2) ≤ dist x y := by
  let t := b / (a - b)
  have ht : 0 ≤ t := div_nonneg hb (sub_nonneg.mpr hba.le)
  have ht₀ : t * (a - b) = b := div_mul_cancel₀ _ (sub_ne_zero.mpr hba.ne')
  have ht₁ : (1 + t) * (a - b) = a := by linarith [add_mul 1 t (a - b)]
  let w := v + t • (v - u)
  obtain ⟨hu, hv⟩ := norm_sub_extension u v ht
  have h := dist_triangle x y (flat w)
  rw [hx, hy, hu, hv] at h
  have hx' : Real.sqrt (((1 + t) * ‖u - v‖) ^ 2 + a ^ 2) =
      (1 + t) * Real.sqrt (‖u - v‖ ^ 2 + (a - b) ^ 2) := by
    conv_lhs => rw [← ht₁]
    exact sqrt_sq_dilate _ _ _ (by linarith)
  have hy' : Real.sqrt ((t * ‖u - v‖) ^ 2 + b ^ 2) =
      t * Real.sqrt (‖u - v‖ ^ 2 + (a - b) ^ 2) := by
    conv_lhs => rw [← ht₀]
    exact sqrt_sq_dilate _ _ _ ht
  rw [hx', hy'] at h
  linarith

private theorem upper_flat_dist_le_of_eq (flat : E → X) {x y : X} {u v : E} {a : ℝ}
    (hx : ∀ w, dist x (flat w) = Real.sqrt (‖u - w‖ ^ 2 + a ^ 2))
    (hy : ∀ w, dist y (flat w) = Real.sqrt (‖v - w‖ ^ 2 + a ^ 2)) :
    ‖u - v‖ ≤ dist x y := by
  by_contra! h
  let d := ‖u - v‖
  let ε := d - dist x y
  have hε : 0 < ε := sub_pos.mpr h
  have hd : 0 < d := lt_of_le_of_lt dist_nonneg h
  let t := a ^ 2 / (d * ε)
  have ht : 0 ≤ t := div_nonneg (sq_nonneg _) (mul_pos hd hε).le
  have ht' : t * (d * ε) = a ^ 2 := div_mul_cancel₀ _ (mul_pos hd hε).ne'
  let w := v + t • (v - u)
  have htri := dist_triangle x y (flat w)
  obtain ⟨hu, hv⟩ := norm_sub_extension u v ht
  rw [hx, hy, hu, hv] at htri
  have hlow : (1 + t) * d ≤ Real.sqrt (((1 + t) * d) ^ 2 + a ^ 2) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    linarith [sq_nonneg a]
  have hhigh : t * d + ε ≤ Real.sqrt ((t * d) ^ 2 + a ^ 2) := by
    change _ ≤ dist x y + Real.sqrt ((t * d) ^ 2 + a ^ 2) at htri
    dsimp only [ε]
    linarith
  have hsq := (sq_le_sq₀ (by positivity : 0 ≤ t * d + ε) (Real.sqrt_nonneg _)).mpr hhigh
  rw [Real.sq_sqrt (by positivity)] at hsq
  nlinarith [sq_pos_of_pos hε, sq_nonneg a]

/-- Two points on the same side of a Euclidean flat, whose distances to that
flat are known, are separated by at least the Euclidean distance between
their model positions. For different heights the joining line meets the
flat, and for equal heights one tests points arbitrarily far along the flat. -/
theorem euclidean_halfSpace_dist_le (flat : E → X) {x y : X} {u v : E} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : ∀ w, dist x (flat w) = Real.sqrt (‖u - w‖ ^ 2 + a ^ 2))
    (hy : ∀ w, dist y (flat w) = Real.sqrt (‖v - w‖ ^ 2 + b ^ 2)) :
    Real.sqrt (‖u - v‖ ^ 2 + (a - b) ^ 2) ≤ dist x y := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [norm_sub_rev, ← neg_sub b a, neg_sq, dist_comm]
    exact upper_flat_dist_le_of_lt flat ha h hy hx
  · simpa [Real.sqrt_sq (norm_nonneg (u - v))] using upper_flat_dist_le_of_eq flat hx hy
  · exact upper_flat_dist_le_of_lt flat hb h hx hy

/-- Squared version in metric coordinates, for use with CAT(0) comparison. -/
theorem euclidean_halfSpace_dist_sq_le (flat : E → X) {x y : X} {u v : E} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : ∀ w, dist x (flat w) ^ 2 = dist u w ^ 2 + a ^ 2)
    (hy : ∀ w, dist y (flat w) ^ 2 = dist v w ^ 2 + b ^ 2) :
    dist u v ^ 2 + (a - b) ^ 2 ≤ dist x y ^ 2 := by
  have root {q : X} {v : E} {c : ℝ}
      (hq : ∀ w, dist q (flat w) ^ 2 = dist v w ^ 2 + c ^ 2) (w : E) :
      dist q (flat w) = Real.sqrt (‖v - w‖ ^ 2 + c ^ 2) := by
    rw [← dist_eq_norm, ← hq, Real.sqrt_sq dist_nonneg]
  have h := euclidean_halfSpace_dist_le flat ha hb (root hx) (root hy)
  rw [← dist_eq_norm] at h
  simpa only [Real.sq_sqrt (by positivity : 0 ≤ dist u v ^ 2 + (a - b) ^ 2)] using (sq_le_sq₀ (Real.sqrt_nonneg _) dist_nonneg).mpr h

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_FlatHullEmbedding
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Isometric realization of the hull of a flat and an apex

Every point of the convex hull of the horizontal base and an apex lies on
an apex-to-base segment. The Euclidean pairwise distance formula on these
segments determines an isometric realization of the entire hull.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace X]

private theorem horizontal_convex :
    Convex ℝ (range (fun v : E ↦ WithLp.toLp 2 (v, (0 : ℝ)))) := by
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ c d _ _ _
  refine ⟨c • u + d • v, ?_⟩
  apply WithLp.ofLp_injective
  simp

private theorem flatApexHull_segment (a : E) (H : ℝ) (z : flatApexHull a H) :
    ∃ v : E, ∃ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap (WithLp.toLp 2 (a,H))
      (WithLp.toLp 2 (v, (0 : ℝ))) t = z.val := by
  have hz : z.val ∈ convexHull ℝ (insert (WithLp.toLp 2 (a, H))
      (range (fun v : E ↦ WithLp.toLp 2 (v, (0 : ℝ))))) := z.property
  rw [convexHull_insert (range_nonempty _), horizontal_convex.convexHull_eq,
    mem_convexJoin] at hz
  rcases hz with ⟨_, rfl : _ = _, _, ⟨v, rfl⟩, hz⟩
  rw [segment_eq_image_lineMap] at hz
  exact ⟨v, hz⟩

private theorem model_ruling_dist_sq (a u v : E) (H s t : ℝ) :
    dist (AffineMap.lineMap (WithLp.toLp 2 (a, H)) (WithLp.toLp 2 (u, (0 : ℝ))) s)
      (AffineMap.lineMap (WithLp.toLp 2 (a, H)) (WithLp.toLp 2 (v, (0 : ℝ))) t) ^ 2 =
      dist (AffineMap.lineMap a u s) (AffineMap.lineMap a v t) ^ 2 +
        ((1 - s) * H - (1 - t) * H) ^ 2 := by
  simp only [dist_eq_norm, AffineMap.lineMap_apply_module, WithLp.prod_norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

/-- A family of apex-to-base segments satisfying the Euclidean distance formula
induces an isometry of the model convex hull with its prescribed endpoint values. -/
theorem flatApexHull_isometry_of_segments (g : E → X) (b : X) (a : E) (H : ℝ) (P : E → ℝ → X)
    (hzero : ∀ v, P v 0 = b) (hone : ∀ v, P v 1 = g v)
    (hdist : ∀ u v {s t : ℝ}, s ∈ Icc 0 1 → t ∈ Icc 0 1 →
      dist (P u s) (P v t) ^ 2 = dist (AffineMap.lineMap a u s) (AffineMap.lineMap a v t) ^ 2 +
        ((1 - s) * H - (1 - t) * H) ^ 2) :
    ∃ f : flatApexHull a H → X, Isometry f ∧
      (∀ v, f ⟨WithLp.toLp 2 (v, 0), flatApexHull_base_mem a H v⟩ = g v) ∧
      f ⟨WithLp.toLp 2 (a, H), flatApexHull_apex_mem a H⟩ = b := by
  choose foot frac hfrac hrep using flatApexHull_segment a H
  let f (z : flatApexHull a H) := P (foot z) (frac z)
  have metric (u v : E) {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
      dist (P u s) (P v t) =
        dist (AffineMap.lineMap (WithLp.toLp 2 (a,H)) (WithLp.toLp 2 (u, (0 : ℝ))) s)
          (AffineMap.lineMap (WithLp.toLp 2 (a,H)) (WithLp.toLp 2 (v, (0 : ℝ))) t) :=
    (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
      ((hdist u v hs ht).trans (model_ruling_dist_sq a u v H s t).symm)
  refine ⟨f, Isometry.of_dist_eq (fun x y ↦ ?_), ?_, ?_⟩
  · change dist (f x) (f y) = dist x.val y.val
    simpa only [f, hrep] using metric (foot x) (foot y) (hfrac x) (hfrac y)
  · intro v
    let z : flatApexHull a H := ⟨_, flatApexHull_base_mem a H v⟩
    have h := metric (foot z) v (hfrac z) (right_mem_Icc.mpr zero_le_one)
    rw [hrep, AffineMap.lineMap_apply_one, hone] at h
    exact dist_eq_zero.mp (h.trans (dist_self _))
  · let z : flatApexHull a H := ⟨_, flatApexHull_apex_mem a H⟩
    have h := metric (foot z) a (hfrac z) (left_mem_Icc.mpr zero_le_one)
    rw [hrep, AffineMap.lineMap_apply_zero, hzero] at h
    exact dist_eq_zero.mp (h.trans (dist_self _))

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_BookFlatHull
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The Euclidean hull of a flat and a tangent point

CAT(0) comparison gives the upper estimate between any two points on the
segments from the apex to the flat. The already determined distances to
the whole flat give the matching lower estimate.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set SharpIntegralFillings

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace X]

/-- The distances between arbitrary points on two rulings of the tangent hull
agree with the Euclidean model. -/
theorem cat0_segment_pair_dist_sq (hX : IsCAT0 X) {g : E → X} (hg : Isometry g)
    {b P Q : X} {a u v : E} {H s t : ℝ} (hH : 0 ≤ H)
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hb : ∀ w, dist b (g w) ^ 2 = dist a w ^ 2 + H ^ 2)
    (hPb : dist b P = s * dist b (g u)) (hPu : dist (g u) P = (1 - s) * dist b (g u))
    (hQb : dist b Q = t * dist b (g v)) (hQv : dist (g v) Q = (1 - t) * dist b (g v)) :
    dist P Q ^ 2 = dist (AffineMap.lineMap a u s) (AffineMap.lineMap a v t) ^ 2 +
      ((1 - s) * H - (1 - t) * H) ^ 2 := by
  have dP := cat0_segment_dist_flat_sq hX hg hs hb hPb hPu
  have dQ := cat0_segment_dist_flat_sq hX hg ht hb hQb hQv
  apply le_antisymm _ (euclidean_halfSpace_dist_sq_le g
    (mul_nonneg (sub_nonneg.mpr hs.2) hH) (mul_nonneg (sub_nonneg.mpr ht.2) hH) dP dQ)
  obtain ⟨γ, _, hγ⟩ := hX.exists_squared_distance_convex
  have hc := hγ b (g v) P t ht
  rw [cat0_eq_fraction_point hγ ht hQb hQv, dist_comm Q P, hPb, mul_pow, hb u,
    dist_comm (g v) P, dP v, hb v] at hc
  rw [dist_comm (AffineMap.lineMap a u s), euclidean_dist_lineMap_sq _ _ _ ht,
    dist_left_lineMap, Real.norm_of_nonneg hs.1, dist_comm v]
  linarith

/-- A point whose squared distances to an isometrically embedded flat have
the Euclidean formula spans an isometric copy of its entire Euclidean convex
hull with the flat. The embedding extends the given flat and sends the
Euclidean apex to the prescribed point. -/
theorem cat0_flatApexHull_isometry (hX : IsCAT0 X) {g : E → X} (hg : Isometry g)
    (b : X) (a : E) (H : ℝ) (hH : 0 ≤ H)
    (hb : ∀ w, dist b (g w) ^ 2 = dist a w ^ 2 + H ^ 2) :
    ∃ f : flatApexHull a H → X, Isometry f ∧
      (∀ v, f ⟨WithLp.toLp 2 (v, 0), flatApexHull_base_mem a H v⟩ = g v) ∧
      f ⟨WithLp.toLp 2 (a, H), flatApexHull_apex_mem a H⟩ = b := by
  obtain ⟨γ, hends, hd, _⟩ := id hX
  have start (v : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      dist b (γ b (g v) t) = t * dist b (g v) := by
    have h := hd b (g v) 0 t (by simp) ht
    simpa [(hends b (g v)).1, abs_of_nonneg ht.1] using h
  have finish (v : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      dist (g v) (γ b (g v) t) = (1 - t) * dist b (g v) := by
    have h := hd b (g v) 1 t (by simp) ht
    simpa [(hends b (g v)).2, abs_of_nonneg (sub_nonneg.mpr ht.2)] using h
  exact flatApexHull_isometry_of_segments g b a H (fun v t ↦ γ b (g v) t)
    (fun v ↦ (hends b (g v)).1) (fun v ↦ (hends b (g v)).2)
    (fun u v _ _ hs ht ↦ cat0_segment_pair_dist_sq hX hg hH hs ht hb
      (start u hs) (finish u hs) (start v ht) (finish v ht))

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_MetricLimitPrice
attribute [-instance] _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Placement prices on a pointed metric ultralimit

For a fixed tensor, the vanishing of its price at a collapsed placement and
the finite-index transport inequality both pass to the metric ultralimit.
Every choice of bounded representatives yields the same price. The proof
uses a single ultrafilter for all finite index types and all price functions.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open Filter Topology HyperbolicObstruction MetricLimit

universe u v
variable {U : Ultrafilter ℕ} {X : ℕ → Type u} [∀ n, MetricSpace (X n)] {o : ∀ n, X n}
variable {A : Type v} [Fintype A]

/-- The weighted transport inequality and the zero price for a collapsed
placement hold on all points of the metric ultralimit. -/
theorem metricLimitPrice_spec (w : A → ℝ) (H : (n : ℕ) → (A → X n) → ℝ)
    (hzero : ∀ n (x : X n), H n (fun _ ↦ x) = 0)
    (hmove : ∀ n p q, dist (H n p) (H n q) ≤ ∑ a, dist (p a) (q a) * w a) :
    (∀ x : Space (U := U) (X := X) (o := o), metricLimitPrice H (fun _ ↦ x) = 0) ∧
    ∀ p q : A → Space (U := U) (X := X) (o := o),
      dist (metricLimitPrice H p) (metricLimitPrice H q) ≤ ∑ a, dist (p a) (q a) * w a := by
  refine ⟨fun x ↦ ?_, fun p q ↦ ?_⟩
  · apply tendsto_nhds_unique (tendsto_sectionPrice w H hzero hmove (fun _ ↦ representative x))
    exact tendsto_const_nhds.congr (fun n ↦ (hzero n _).symm)
  · simpa only [metricLimitPrice, Function.comp_apply, point_representative] using
      dist_sectionPrice_le w H hzero hmove (representative ∘ p) (representative ∘ q)

/-- Convexity along synchronized geodesics passes to the quotient prices in a
CAT(0) ultralimit. -/
theorem metricLimitPrice_jointConvex (hX : ∀ n, CATZero (X n)) (w : A → ℝ)
    (H : (n : ℕ) → (A → X n) → ℝ) (hzero : ∀ n (x : X n), H n (fun _ ↦ x) = 0)
    (hmove : ∀ n p q, dist (H n p) (H n q) ≤ ∑ a, dist (p a) (q a) * w a)
    (hconv : ∀ n p q t, t ∈ Set.Icc (0 : ℝ) 1 →
      H n (fun a ↦ CATZero.segment (hX n) (p a) (q a) t) ≤ (1-t) * H n p + t * H n q)
    (p q : A → Space (U := U) (X := X) (o := o)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    metricLimitPrice H (fun a ↦ CATZero.segment (MetricLimit.catZero hX) (p a) (q a) t) ≤
      (1-t) * metricLimitPrice H p + t * metricLimitPrice H q := by
  let m (a : A) := MetricLimit.segment hX (representative (p a)) (representative (q a)) t
  have hm := tendsto_metricLimitPrice w H hzero hmove m
  have he (a : A) : point (m a) = CATZero.segment (MetricLimit.catZero hX) (p a) (q a) t := by
    simp only [m, point_segment hX _ _ ht, point_representative]
  rw [show point ∘ m = _ by exact funext he] at hm
  apply le_of_tendsto_of_tendsto' hm
    (((tendsto_sectionPrice w H hzero hmove (representative ∘ p)).const_mul (1-t)).add
      ((tendsto_sectionPrice w H hzero hmove (representative ∘ q)).const_mul t))
  intro n
  simpa only [Function.comp_apply, m, segment_val hX _ _ ht] using
    hconv n (fun a ↦ (representative (p a)).val n) (fun a ↦ (representative (q a)).val n) t ht

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_Book_BookBlowup
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2 _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pointed blow-ups with placement prices

A transport-controlled price on a finite list of sites descends to the pointed
metric ultralimit. Its value is the limit for every bounded representative
of a placement, so one can use the explicit page and geodesic representatives.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Book

open HyperbolicObstruction Filter
open scoped Topology Classical

variable {X : Type*} [MetricSpace X]

variable (ω : Ultrafilter ℕ) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (o : X)

private theorem stagePrice_transport {I : Type*} [Fintype I] (price : (I → X) → ℝ) (w : I → ℝ)
    (ht : ∀ u v, dist (price u) (price v) ≤ ∑ i, dist (u i) (v i) * w i)
    (n : ℕ) (u v : I → Stage hs n X) :
    dist (stagePrice hs price n u) (stagePrice hs price n v) ≤ ∑ i, dist (u i) (v i) * w i := by
  simp only [stagePrice, Real.dist_eq, ← sub_div, abs_div, abs_of_pos (hs n)]
  rw [div_eq_inv_mul]
  simpa only [Real.dist_eq, MetricScale.dist_eq, mul_assoc, ← Finset.mul_sum] using
    mul_le_mul_of_nonneg_left (ht (fun i ↦ (u i).val) (fun i ↦ (v i).val)) (inv_nonneg.mpr (hs n).le)

/-- A finite placement price has a common value on the ultralimit for all
representatives of each site. The collapsed price and weighted transport
inequality are inherited from the original space. -/
theorem exists_blowup_placement_price {I : Type*} [Fintype I]
    (w : I → ℝ) (price : (I → X) → ℝ)
    (hz : ∀ p : X, price (fun _ ↦ p) = 0)
    (ht : ∀ u v, dist (price u) (price v) ≤ ∑ i, dist (u i) (v i) * w i) :
    ∃ D : (I → Blowup ω hs o) → ℝ,
      (∀ z : I → BlowupSection ω hs o,
        Tendsto (fun n ↦ price (fun i ↦ ((z i).val n).val) / s n) (ω : Filter ℕ)
          (𝓝 (D (fun i ↦ MetricLimit.point (z i))))) ∧
      (∀ b, D (fun _ ↦ b) = 0) ∧
      ∀ u v, dist (D u) (D v) ≤ ∑ i, dist (u i) (v i) * w i := by
  let H := stagePrice hs price
  have hzero (n : ℕ) (p : Stage hs n X) : H n (fun _ ↦ p) = 0 := by
    simp [H, stagePrice, hz]
  have hmove := stagePrice_transport hs price w ht
  exact ⟨_, tendsto_metricLimitPrice w H hzero hmove,
    metricLimitPrice_spec w H hzero hmove⟩

/-- Repeated limiting sites and different representatives give the same
diagonal price. Only the transport inequality at the given arity is needed. -/
theorem tendsto_blowupDiagonal {I : Type*} [Fintype I] [Nonempty I]
    (δ : Finset X → ℝ) (hz : ∀ x, δ {x} = 0)
    (ht : ∀ u v : I → X, dist (δ (Finset.univ.image u)) (δ (Finset.univ.image v))
      ≤ ∑ i, dist (u i) (v i)) (z : I → BlowupSection ω hs o) :
    Tendsto (fun n ↦ δ (Finset.univ.image fun i ↦ ((z i).val n).val) / s n)
      (ω : Filter ℕ)
      (𝓝 (blowupDiagonal ω hs o δ (Finset.univ.image fun i ↦ MetricLimit.point (z i)))) := by
  let b (i : I) := MetricLimit.point (z i)
  let r (i : I) := representative ω hs o (b i)
  obtain ⟨D, hD, _, _⟩ := exists_blowup_placement_price ω hs o (fun _ : I ↦ 1)
    (fun u ↦ δ (Finset.univ.image u))
    (by simpa only [Finset.image_const Finset.univ_nonempty] using hz) (by simpa using ht)
  have hc := hD r
  have he : (fun i ↦ MetricLimit.point (r i)) = b := funext (fun i ↦ representative_point _ _ _ _)
  rw [he] at hc
  have hval : blowupDiagonal ω hs o δ (Finset.univ.image b) = D b := by
    simpa only [blowupDiagonal, Finset.image_image, Function.comp_def, r] using hc.limUnder_eq
  rw [show (fun i ↦ MetricLimit.point (z i)) = b from rfl, hval]
  exact hD z

/-- Every choice of bounded representatives computes the constructed spectral
price of every placed tensor in the pointed blow-up. -/
theorem tendsto_blowupSpectralPrices {K : Type*} [Field K] (H : SpectralPlacementPrices K X)
    {I : Type} [Fintype I] (T : SiteTensor.Raw.{0} I K) (z : I → BlowupSection ω hs o) :
    Tendsto (fun n ↦ H.price T (fun i ↦ ((z i).val n).val) / s n) (ω : Filter ℕ)
      (𝓝 ((blowupSpectralPrices ω hs o H).price T (MetricLimit.point ∘ z))) := by
  refine tendsto_metricLimitPrice (fun i ↦ Real.logb 2 (Fintype.card (T.Leg i)))
    (stagePrice hs (H.price T)) ?_ ?_ z
  · intro n p
    simp [stagePrice, H.collapsed]
  · exact stagePrice_transport hs (H.price T) _ (H.transport T)

/-- Synchronized geodesic convexity of a tensor price persists for that
tensor in the pointed blow-up. -/
theorem blowupSpectralPrices_jointConvex {K : Type*} [Field K] (P : SpectralPlacementPrices K X)
    (hX : CATZero X) {I : Type} [Fintype I] (T : SiteTensor.Raw.{0} I K)
    (hc : ∀ u v : I → X, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      P.price T (fun i ↦ CATZero.segment hX (u i) (v i) t) ≤
        (1 - t) * P.price T u + t * P.price T v)
    (u v : I → Blowup ω hs o) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    (blowupSpectralPrices ω hs o P).price T
        (fun i ↦ CATZero.segment (blowup_catZero hX ω hs o) (u i) (v i) t) ≤
      (1 - t) * (blowupSpectralPrices ω hs o P).price T u +
        t * (blowupSpectralPrices ω hs o P).price T v := by
  refine metricLimitPrice_jointConvex (fun _ ↦ MetricScale.catZero hX)
    (fun i ↦ Real.logb 2 (Fintype.card (T.Leg i))) (stagePrice hs (P.price T))
    (fun _ _ ↦ by simp [stagePrice, P.collapsed])
    (stagePrice_transport hs _ _ (P.transport T)) ?_ u v ht
  intro n x y r hr
  dsimp only [stagePrice]
  simp only [MetricScale.val_segment hX _ _ hr]
  simpa only [add_div, mul_div_assoc] using
    div_le_div_of_nonneg_right (hc (fun i ↦ (x i).val) (fun i ↦ (y i).val) r hr) (hs n).le

/-- Taking the price of the occupied diagonal commutes with the pointed blow-up.
The equality holds for every finite set of limit sites, regardless of its
ambient universe. -/
theorem blowupDiagonal_spectralPrices {K : Type*} [Field K] (P : SpectralPlacementPrices K X)
    (S : Finset (Blowup ω hs o)) (hS : S.Nonempty) :
    blowupDiagonal ω hs o P.diagonal S = (blowupSpectralPrices ω hs o P).diagonal S := by
  let b (i : Fin S.card) := (S.equivFin.symm i).val
  let z (i : Fin S.card) := representative ω hs o (b i)
  let _ : Nonempty (Fin S.card) := Fin.pos_iff_nonempty.mp hS.card_pos
  have hb : Finset.univ.image b = S := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (S.equivFin.symm i).prop
    · intro hy
      exact ⟨S.equivFin ⟨y, hy⟩, by simp [b]⟩
  have hr : MetricLimit.point ∘ z = b := funext (fun i ↦ representative_point _ _ _ _)
  have h₁ := tendsto_blowupDiagonal ω hs o P.diagonal P.diagonal_singleton P.diagonal_transport z
  have hzset : (Finset.univ.image fun i ↦ MetricLimit.point (z i)) = S := by
    change Finset.univ.image (MetricLimit.point ∘ z) = S
    rw [hr, hb]
  rw [hzset] at h₁
  have h₂ := tendsto_blowupSpectralPrices ω hs o P (SiteTensor.Raw.diagonal (Fin S.card) K (Fin 2)) z
  rw [hr, SpectralPlacementPrices.price_binaryDiagonal_eq, hb] at h₂
  exact tendsto_nhds_unique h₁ (by simpa only [P.price_binaryDiagonal_eq] using h₂)

end Book

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_Book_BookMarginal
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two outward width increments

For a finite configuration containing the origin, dilating its old sites sends
the width increment for a new site to an integral on the normal cone.
Submodularity lets us include the additional tangent direction in this cone
when the contracted sites can be added at no cost.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace Book

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace Classical

section Width

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Adjoining a direction cuts the old supporting normals by its hemisphere. -/
theorem sphereMarginal_insert [MeasurableSpace (Metric.sphere (0 : V) 1)]
    (σ : Measure (Metric.sphere (0 : V) 1)) (S : Finset V) (v X : V) :
    sphereMarginal σ (insert X S) v =
      ∫ n in (Subtype.val ⁻¹' normalConeAtZero S) ∩ {n | ⟪(n : V), X⟫_ℝ ≤ 0},
        max 0 ⟪(n : V), v⟫_ℝ ∂σ := by
  have heq : (Subtype.val : Metric.sphere (0 : V) 1 → V) ⁻¹' normalConeAtZero (insert X S) =
      (Subtype.val ⁻¹' normalConeAtZero S) ∩ {n | ⟪(n : V), X⟫_ℝ ≤ 0} := by
    ext n
    simp [normalConeAtZero, and_comm]
  simp only [sphereMarginal, heq]

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

omit [BorelSpace V] in
/-- Rescaling about the occupied origin identifies the right difference quotient
with a width increment at reciprocal dilation. -/
theorem widthIncrement_inv (S : Finset V) (hS : S.Nonempty) (v : V) {h : ℝ}
    (hh : 0 < h) :
    (meanWidth (insert (h • v) S) (Finset.insert_nonempty _ _) - meanWidth S hS) / h =
      widthIncrement S hS v h⁻¹ := by
  have heq := meanWidth_smul (insert (h • v) S) (Finset.insert_nonempty _ _)
    (inv_nonneg.mpr hh.le)
  simp only [Finset.image_insert, inv_smul_smul₀ hh.ne'] at heq
  rw [widthIncrement, heq, meanWidth_smul S hS (inv_nonneg.mpr hh.le)]
  ring

/-- Equation `eq:width-marginal` for the manuscript's normalized sphere measure. -/
theorem tendsto_widthIncrement_sphere (b : Metric.sphere (0 : V) 1) {S : Finset V}
    (h0 : 0 ∈ S) (v : V) :
    Tendsto (widthIncrement S ⟨0, h0⟩ v) atTop (𝓝 (sphereMarginal (widthSphereMeasure b) S v)) := by
  have hl := tendsto_meanWidth_insert_smul_sub h0 v
  rw [gaussian_normalConeIntegral_eq_sphereIntegral b S v] at hl
  unfold widthIncrement
  simpa only [sphereMarginal, max_comm (0 : ℝ)] using hl

/-- Independence removes the point on the other page from the old diagonal.
The old flat then gives the first width increment. The contracted configurations
`A M i` have the tangent width as their rescaled limit. Together with
submodularity and enclosure of these sites at no cost, these facts imply the
comparison of normal-cone integrals in the book proof. -/
theorem sphereMarginal_le_with_tangent (b : Metric.sphere (0 : V) 1) {α ι : Type*} [DecidableEq α]
    (δ : Finset α → ℝ) (hsub : IntersectingSubmodular δ)
    (hmono : ∀ ⦃S T⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    {l : Filter ι} [l.NeBot] (h : ι → ℝ) (hh : Tendsto h l (𝓝[>] 0))
    (P : Finset α) (z : ι → α) (A : ℝ → ι → Finset α)
    {S : Finset V} (h0 : 0 ∈ S) (v X : V)
    (hflat : ∀ᶠ i in l, δ (insert (z i) P) - δ P =
      meanWidth (insert (h i • v) S) (Finset.insert_nonempty _ _) -
        meanWidth S ⟨0, h0⟩)
    (hadd : ∀ M > 0, ∀ᶠ i in l, (A M i).Nonempty ∧ δ (P ∪ A M i) = δ P)
    (htangent : ∀ M > 0, Tendsto (fun i => (δ (insert (z i) (A M i)) - δ (A M i)) / h i)
      l (𝓝 (widthIncrement (insert X S) (Finset.insert_nonempty _ _) v M))) :
    sphereMarginal (widthSphereMeasure b) S v ≤ sphereMarginal (widthSphereMeasure b) (insert X S) v := by
  have hlim : Tendsto (fun i => (δ (insert (z i) P) - δ P) / h i) l
      (𝓝 (sphereMarginal (widthSphereMeasure b) S v)) := by
    apply ((tendsto_widthIncrement_sphere b h0 v).comp (tendsto_inv_nhdsGT_zero.comp hh)).congr'
    filter_upwards [hflat, hh.eventually self_mem_nhdsWithin] with i hi hh'
    rw [hi]
    exact (widthIncrement_inv S ⟨0, h0⟩ v hh').symm
  apply ge_of_tendsto (tendsto_widthIncrement_sphere b (Finset.mem_insert_of_mem h0) v)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  apply le_of_tendsto_of_tendsto hlim (htangent M hM)
  filter_upwards [hadd M hM, hh.eventually self_mem_nhdsWithin] with i hi hi0
  apply div_le_div_of_nonneg_right _ (le_of_lt (show 0 < h i from hi0))
  have hinc := intersectingSubmodular_union_increment hsub hmono hi.1
    (Finset.subset_union_right (s₁ := P)) {z i}
  have hpinc := hmono (Finset.insert_nonempty (z i) P)
    (Finset.insert_subset_insert (z i) (Finset.subset_union_left (s₂ := A M i)))
  simp only [Finset.union_singleton, hi.2] at hinc
  linarith

end Width

section CornerCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem zero_mem_centeredCorners (C : Finset E) (y : E) : 0 ∈ centeredCorners C y :=
  Finset.mem_insert_self _ _

/-- Passing to the convex hull preserves the supporting normal directions. -/
theorem normalCone_convexHull (C : Set E) (y : E) :
    normalCone (convexHull ℝ C) y = normalCone C y := by
  ext n
  constructor
  · exact fun h z hz => h z (subset_convexHull ℝ C hz)
  · intro hn z hz
    let u := (n : Lift E).fst
    have hf (x : E) : ⟪(n : Lift E), horizontal (x - y)⟫_ℝ = ⟪u, x⟫_ℝ - ⟪u, y⟫_ℝ := by
      simp [horizontal, u, inner_sub_right]
    rw [hf, sub_nonpos]
    apply convexHull_min (t := {x | ⟪u, x⟫_ℝ ≤ ⟪u, y⟫_ℝ}) _ _ hz
    · intro w hw
      exact sub_nonpos.mp ((hf w) ▸ (hn w hw))
    · exact convex_halfSpace_le (.mk (fun a b => inner_add_right _ _ _)
        (fun r a => real_inner_smul_right _ _ _)) _

theorem centeredCorners_normalCone (C : Finset E) (y : E) :
    (Subtype.val : LiftSphere E → Lift E) ⁻¹' normalConeAtZero (centeredCorners C y) =
      normalCone (convexHull ℝ (C : Set E)) y := by
  rw [normalCone_convexHull]
  ext n
  simp [normalConeAtZero, centeredCorners, normalCone]

end CornerCone

end Book

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_Book_BookPriceFlat
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The increment on the old page

Independence removes the opposite-page point from the difference of prices.
The flat law on the original chart and invariance of mean width under
translation and isometric embedding then give the required lifted increment.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace Book

open Set
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem meanWidth_centeredHorizontal (T : Finset E) (hT : T.Nonempty) (y : E) :
    meanWidth (T.image fun z => horizontal (z - y)) (hT.image _) = meanWidth T hT := by
  have h := meanWidth_linearIsometry (horizontalLinearIsometry (E := E))
    (T.image (· + -y)) (hT.image _)
  rw [meanWidth_translate T hT] at h
  change meanWidth ((T.image (· + -y)).image horizontal) _ = _ at h
  simpa only [Finset.image_image, Function.comp_def, sub_eq_add_neg] using h

/-- The `hflat` identity of the outward increment. The additive constant
`k` is the price of adjoining `x` over the corners, independent of the
other chart sites by equation `eq:book-independence`. -/
theorem price_increment_on_old_page {X : Type*}
    (δ : Finset X → ℝ) (c : E → X) (x : X) {U : Set E} (C : Finset E) (k : ℝ)
    (hC : (C : Set E) ⊆ U)
    (hflat : ∀ T : Finset E, ∀ hT : T.Nonempty, (T : Set E) ⊆ U →
      δ (T.image c) = meanWidth T hT)
    (hind : ∀ T : Finset E, C ⊆ T → (T : Set E) ⊆ U →
      δ (insert x (T.image c)) = δ (T.image c) + k)
    (y e : E) (h : ℝ) (hy : y ∈ U) (hz : y + h • e ∈ U) :
    δ (insert (c (y + h • e)) (oldConfiguration c x C y)) - δ (oldConfiguration c x C y) =
      meanWidth (insert (h • horizontal e) (centeredCorners C y)) (Finset.insert_nonempty _ _) -
        meanWidth (centeredCorners C y) (Finset.insert_nonempty _ _) := by
  let T := insert y C
  let z := y + h • e
  have hT : T.Nonempty := Finset.insert_nonempty _ _
  have hCT : C ⊆ T := Finset.subset_insert _ _
  have hTU : (T : Set E) ⊆ U := by simpa [T] using Set.insert_subset hy hC
  have hzU : (↑(insert z T) : Set E) ⊆ U := by simpa only [Finset.coe_insert] using Set.insert_subset hz hTU
  have hOld := hind T hCT hTU
  have hNew := hind (insert z T) (hCT.trans (Finset.subset_insert _ _)) hzU
  have hW := meanWidth_centeredHorizontal T hT y
  have hW' := meanWidth_centeredHorizontal (insert z T) (Finset.insert_nonempty _ _) y
  have hA : T.image (fun w => horizontal (w - y)) = centeredCorners C y := by
    simpa only [T, Finset.image_insert, sub_self] using
      show insert (horizontal (0 : E)) (C.image fun w => horizontal (w - y)) = centeredCorners C y from rfl
  have hB : (insert z T).image (fun w => horizontal (w - y)) =
      insert (h • horizontal e) (centeredCorners C y) := by
    rw [Finset.image_insert, hA]
    congr 1
    change horizontal (y + h • e - y) = h • horizontal e
    simp [horizontal, ← WithLp.toLp_smul]
  rw [show meanWidth (centeredCorners C y) (Finset.insert_nonempty _ _) = meanWidth T hT by
    simpa only [hA] using hW]
  rw [show meanWidth (insert (h • horizontal e) (centeredCorners C y)) (Finset.insert_nonempty _ _) =
      meanWidth (insert z T) (Finset.insert_nonempty _ _) by simpa only [hB] using hW']
  rw [← hflat T hT hTU, ← hflat (insert z T) (Finset.insert_nonempty _ _) hzU]
  change δ (insert (c z) (insert x (T.image c))) - δ (insert x (T.image c)) = _
  rw [Finset.insert_comm, ← Finset.image_insert, hOld, hNew]
  ring

variable {X : Type*}

/-- Contracting occupied sites toward an occupied center costs nothing to
adjoin. Each contraction lies between two of the original sites. -/
theorem price_union_contractedSites (δ : Finset X → ℝ) (γ : X → X → ℝ → X)
    (hseg : ∀ (T : Finset X) (u v : X), u ∈ T → v ∈ T → ∀ t ∈ Icc (0 : ℝ) 1,
      δ (insert (γ u v t) T) = δ T)
    (P : Finset X) {y : X} (hy : y ∈ P) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    δ (P ∪ contractedSites γ y P t) = δ P := by
  have h (T : Finset X) (hT : T ⊆ P) : δ (P ∪ T.image (fun q => γ y q t)) = δ P := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert q T _ ih =>
      rw [Finset.image_insert, Finset.union_insert, hseg _ y q
        (Finset.mem_union_left _ hy)
        (Finset.mem_union_left _ (hT (Finset.mem_insert_self _ _))) _ ht]
      exact ih ((Finset.subset_insert _ _).trans hT)
  unfold contractedSites
  rw [Finset.union_insert, Finset.insert_eq_of_mem (Finset.mem_union_left _ hy)]
  exact h P (Finset.Subset.refl _)

end Book

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_Book_BookFacetPrice
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_aux _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_left _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_right
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Outward comparison for a doubled cube

The old increment is computed in page coordinates, and contracted placements
have limiting prices in the tangent hull. These data give the normal-cone
inequality required by the cross-distance theorem.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace Book

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace Classical

variable {X : Type*}

private theorem evaluate_insert_congr {V A : Type*}
    (f : (T : Finset V) → T.Nonempty → A) {d₁ d₂ : DecidableEq V} {v : V} {T : Finset V}
    {h₁ : (@insert V _ (@Finset.instInsert V d₁) v T).Nonempty}
    {h₂ : (@insert V _ (@Finset.instInsert V d₂) v T).Nonempty} :
    f (@insert V _ (@Finset.instInsert V d₁) v T) h₁ =
      f (@insert V _ (@Finset.instInsert V d₂) v T) h₂ := by
  cases Subsingleton.elim d₁ d₂
  rfl

section Chart

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι

set_option maxHeartbeats 700000 in
/-- At each exterior differentiability point, the tangent price is the limiting
price of the configurations at fractions `hM`, divided by `h`. The flat page
law, corner independence and the segment property then yield
`FacetOutwardComparison` for the chart's distance to the fixed opposite point. -/
theorem facetOutwardComparison_of_contracted_prices [MetricSpace X]
    (δ : Finset X → ℝ) (γ : X → X → ℝ → X) (c : E → X) (x : X) (i : ι)
    (b : LiftSphere E)
    (hsub : IntersectingSubmodular δ)
    (hmono : ∀ ⦃S T : Finset X⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hseg : ∀ (T : Finset X) (u v : X), u ∈ T → v ∈ T → ∀ t ∈ Icc (0 : ℝ) 1,
      δ (insert (γ u v t) T) = δ T)
    (hflat : ∀ T : Finset E, ∀ hT : T.Nonempty, (T : Set E) ⊆ coordinateCube ι 2 →
      δ (T.image c) = meanWidth T hT)
    (k : ℝ) (hind : ∀ T : Finset E, coordinateCubeCorners ι 1 ⊆ T →
      (T : Set E) ⊆ coordinateCube ι 2 → δ (insert x (T.image c)) = δ (T.image c) + k)
    {J : Type*} {l : Filter J} [l.NeBot] (h : J → ℝ) (hh : Tendsto h l (𝓝[>] 0))
    (htangent : ∀ y ∈ interior (coordinateCube ι 2), 1 < y i → 0 < dist (c y) x →
      DifferentiableAt ℝ (fun w => dist (c w) x) y → ∀ M > 0,
      let e := EuclideanSpace.single i (1 : ℝ)
      let P := oldConfiguration c x (coordinateCubeCorners ι 1) y
      let Xy := liftedDirection (gradient (fun w => dist (c w) x) y) (dist (c y) x)
      let S := insert Xy (centeredCorners (coordinateCubeCorners ι 1) y)
      Tendsto (fun j =>
        let A := contractedSites γ (c y) P (h j * M)
        (δ (insert (c (y + h j • e)) A) - δ A) / h j) l
        (𝓝 (widthIncrement S (Finset.insert_nonempty _ _) (horizontal e) M))) :
    FacetOutwardComparison (widthSphereMeasure b) i (fun w => dist (c w) x) := by
  intro y hy hyi hpos hdiff
  let C := coordinateCubeCorners ι 1
  let e := EuclideanSpace.single i (1 : ℝ)
  let P := oldConfiguration c x C y
  let Xy := liftedDirection (gradient (fun w => dist (c w) x) y) (dist (c y) x)
  have hC : (C : Set E) ⊆ coordinateCube ι 2 := by
    refine Subset.trans ?_ (coordinateCube_one_subset_interior_two.trans interior_subset)
    rw [← convexHull_coordinateCubeCorners (ι := ι) (show 0 ≤ (1 : ℝ) by norm_num)]
    exact subset_convexHull _ _
  have hh0 : Tendsto h l (𝓝 0) := (tendsto_nhdsWithin_iff.mp hh).1
  have hfn : Tendsto (fun j => y + h j • e) l (𝓝 y) := by
    simpa using (tendsto_const_nhds (x := y)).add (hh0.smul (tendsto_const_nhds (x := e)))
  have hlimit := sphereMarginal_le_with_tangent b δ hsub hmono h hh P
    (fun j => c (y + h j • e)) (fun M j => contractedSites γ (c y) P (h j * M))
    (S := centeredCorners C y) (zero_mem_centeredCorners C y) (horizontal e) Xy
    (by
      filter_upwards [hfn (mem_interior_iff_mem_nhds.mp hy)] with j hz
      refine (price_increment_on_old_page δ c x C k hC hflat hind y e (h j)
        (interior_subset hy) hz).trans ?_
      apply congrArg (· - meanWidth (centeredCorners C y) ⟨0, zero_mem_centeredCorners C y⟩)
      exact evaluate_insert_congr (fun T hT => meanWidth T hT))
    (by
      intro M hM
      have hprod : Tendsto (fun j => h j * M) l (𝓝 0) := by
        simpa using hh0.mul_const M
      filter_upwards [hprod (Iio_mem_nhds (zero_lt_one' ℝ)), hh.eventually self_mem_nhdsWithin]
        with j hj hp
      refine ⟨Finset.insert_nonempty _ _, price_union_contractedSites δ γ hseg _ ?_
        ⟨mul_nonneg (le_of_lt (show 0 < h j from hp)) hM.le, le_of_lt hj⟩⟩
      simp [P, oldConfiguration])
    (by
      intro M hM
      have hl := htangent y hy hyi hpos hdiff M hM
      convert hl using 2
      all_goals try with_reducible_and_instances rfl
      exact evaluate_insert_congr (fun T hT => widthIncrement T hT (horizontal e) M))
  rw [sphereMarginal_insert] at hlimit
  simpa only [sphereMarginal, centeredCorners_normalCone, C,
    convexHull_coordinateCubeCorners (zero_le_one' ℝ), outwardWeight, Xy, e] using hlimit

end Chart
end Book

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_Book_BookTangent
attribute [-instance] _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.TangentRay.instPseudoMetricSpace _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.HyperbolicObstruction.CATZero.tangentDist_zero_left _root_.OAI.HyperbolicObstruction.CATZero.tangentDist_zero_right
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tangent distances from an isometric patch to an ambient geodesic

At a point where the distance to a fixed ambient point is differentiable in
flat coordinates, its gradient determines the distances between the rescaled
flat and the rescaled geodesic toward that point. This proves the limit in
`eq:book-tangent` using squared-distance comparison at the two opposite
directions of the flat.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Book

open Filter Set HyperbolicObstruction
open scoped Topology RealInnerProductSpace

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The derivative of the squared distance along a line, in difference quotient form. -/
private theorem sq_slope {f : E → ℝ} {y g : E} (hg : HasGradientAt f g y) (w : E) :
    Tendsto (fun h : ℝ ↦ (f (y + h • w) ^ 2 - f y ^ 2) / h)
      (𝓝[>] 0) (𝓝 (2 * f y * ⟪g, w⟫)) := by
  have hline : HasDerivAt (fun h : ℝ ↦ y + h • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
  have hf := hg.hasFDerivAt
  have hcomp : HasDerivAt (fun h : ℝ ↦ f (y + h • w)) ⟪g,w⟫ 0 := by
    exact (show HasFDerivAt f (InnerProductSpace.toDual ℝ E g) (y + (0 : ℝ) • w) by
      simpa using hf).comp_hasDerivAt 0 hline
  simpa [div_eq_inv_mul, mul_assoc] using (hcomp.pow 2).tendsto_slope_zero_right

/-- For `h ↓ 0`, the square of the rescaled distance from the point at
fraction `hM` on the geodesic to the point with flat coordinates `y + hv`
converges to the polarized Euclidean expression in `eq:book-tangent`. -/
theorem tendsto_tangent_dist_sq (hX : CATZero X) {U : Set E} {φ : E → X}
    (hφ : ∀ u ∈ U, ∀ z ∈ U, dist (φ u) (φ z) = dist u z)
    {y g : E} (hy : U ∈ 𝓝 y) (x : X)
    (hg : HasGradientAt (fun u ↦ dist (φ u) x) g y) (v : E) {M : ℝ} (hM : 0 ≤ M) :
    Tendsto (fun h : ℝ ↦ (dist (CATZero.segment hX (φ y) x (h * M))
      (φ (y + h • v)) / h) ^ 2) (𝓝[>] 0)
      (𝓝 (M ^ 2 * dist (φ y) x ^ 2 + ‖v‖ ^ 2 + 2 * M * dist (φ y) x * ⟪g, v⟫)) := by
  let f (z : E) := dist (φ z) x
  let P (h : ℝ) := CATZero.segment hX (φ y) x (h * M)
  let Z (w : E) (h : ℝ) := φ (y + h • w)
  let A (w : E) (h : ℝ) := (dist (P h) (Z w h) / h) ^ 2
  let B (w : E) (h : ℝ) := M ^ 2 * f y ^ 2 + (1 - h * M) * ‖w‖ ^ 2 +
    M * ((f (y + h • w) ^ 2 - f y ^ 2) / h)
  let L (w : E) := M ^ 2 * f y ^ 2 + ‖w‖ ^ 2 + 2 * M * f y * ⟪g,w⟫
  change Tendsto (A v) _ (𝓝 (L v))
  have hzero : Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hscale : Tendsto (fun h : ℝ ↦ h * M) (𝓝[>] 0) (𝓝 0) := by
    simpa using hzero.mul_const M
  have hpar : ∀ᶠ h : ℝ in 𝓝[>] 0, h * M ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, hscale.eventually_lt_const zero_lt_one]
      with h hh h₁
    exact ⟨mul_nonneg (le_of_lt hh) hM, h₁.le⟩
  have hin (w : E) : ∀ᶠ h : ℝ in 𝓝[>] 0, y + h • w ∈ U := by
    have hlim : Tendsto (fun h : ℝ ↦ y + h • w) (𝓝[>] 0) (𝓝 y) := by
      simpa using (hzero.smul_const w).const_add y
    exact hlim hy
  have hdist (w : E) : ∀ᶠ h : ℝ in 𝓝[>] 0, dist (Z w h) (φ y) = h * ‖w‖ := by
    filter_upwards [hin w, self_mem_nhdsWithin] with h hin' hh
    dsimp only [Z]
    rw [hφ _ hin' y (mem_of_mem_nhds hy), dist_eq_norm]
    simp [norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < h from hh)]
  have hupper (w : E) : ∀ᶠ h : ℝ in 𝓝[>] 0, A w h ≤ B w h := by
    filter_upwards [hpar, hdist w, self_mem_nhdsWithin] with h hp hd hh
    have hc := CATZero.segment_cn hX (φ y) x (Z w h) hp
    rw [hd, dist_comm (Z w h)] at hc
    change dist (P h) (Z w h) ^ 2 ≤ _ at hc
    change (dist (P h) (Z w h) / h) ^ 2 ≤ _
    dsimp only [B, f]
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos (show 0 < h from hh))]
    calc
      _ ≤ _ := hc
      _ = _ := by dsimp only [Z]; field_simp [(show 0 < h from hh).ne'] <;> ring
  have hB (w : E) : Tendsto (B w) (𝓝[>] 0) (𝓝 (L w)) := by
    have hs := (sq_slope hg w).const_mul M
    have hl := (tendsto_const_nhds (x := M ^ 2 * f y ^ 2)).add
      (((tendsto_const_nhds (x := 1)).sub hscale).mul_const (‖w‖ ^ 2))
    convert! hl.add hs using 2
    all_goals try with_reducible_and_instances rfl
    dsimp [L, f]
    ring
  let D := M ^ 2 * f y ^ 2 + ‖v‖ ^ 2
  have hpair : ∀ᶠ h : ℝ in 𝓝[>] 0, 2 * D ≤ A v h + A (-v) h := by
    filter_upwards [hin v, hin (-v), hdist v, hdist (-v), hpar, self_mem_nhdsWithin]
      with h hv hn hd hd' hp hh
    have hh' : 0 < h := hh
    have hdiff : y + h • v - (y + h • -v) = (2 * h) • v := by
      rw [smul_neg, two_mul, add_smul]; abel
    have hspan : dist (Z v h) (Z (-v) h) = 2 * h * ‖v‖ := by
      dsimp only [Z]
      rw [hφ _ hv _ hn, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
    rw [norm_neg] at hd'
    have hc := CATZero.cn_of_dist hX (x := Z v h) (y := Z (-v) h)
      (p := φ y) (P h) (t := 1 / 2) (by norm_num)
      (by rw [hd, hspan]; ring) (by rw [dist_comm, hd', hspan]; ring)
    rw [dist_comm (P h) (φ y), CATZero.segment_left hX (φ y) x hp, hspan] at hc
    dsimp only [D, A, f]
    rw [div_pow, div_pow, ← add_div, le_div_iff₀ (sq_pos_of_pos hh')]
    linarith only [hc]
  have hlower : ∀ᶠ h : ℝ in 𝓝[>] 0, 2 * D - B (-v) h ≤ A v h := by
    filter_upwards [hpair, hupper (-v)] with h hp hu
    linarith
  have hlowlim : Tendsto (fun h ↦ 2 * D - B (-v) h) (𝓝[>] 0) (𝓝 (L v)) := by
    have heq : 2 * D - L (-v) = L v := by
      dsimp [D, L]
      rw [norm_neg, inner_neg_right]
      ring
    rw [← heq]
    exact tendsto_const_nhds.sub (hB (-v))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlowlim (hB v) hlower (hupper v)

/-- Rescaled distances converge to the actual Euclidean distance between the
lifted direction and the horizontal test point. -/
theorem tendsto_tangent_dist (hX : CATZero X) {U : Set E} {φ : E → X}
    (hφ : ∀ u ∈ U, ∀ z ∈ U, dist (φ u) (φ z) = dist u z)
    {y g : E} (hy : U ∈ 𝓝 y) (x : X)
    (hg : HasGradientAt (fun u ↦ dist (φ u) x) g y) (v : E) {M : ℝ} (hM : 0 ≤ M) :
    Tendsto (fun h : ℝ ↦ dist (CATZero.segment hX (φ y) x (h * M)) (φ (y + h • v)) / h)
      (𝓝[>] 0) (𝓝 (dist (M • liftedDirection g (dist (φ y) x)) (horizontal v))) := by
  have hlip : LipschitzOnWith 1 (fun u ↦ dist (φ u) x) U := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu z hz
    simpa [hφ u hu z hz] using dist_dist_dist_le_left (φ u) (φ z) x
  have hgnorm : ‖g‖ ≤ 1 := by simpa using hg.hasFDerivAt.le_of_lipschitzOn hy hlip
  have hs := tendsto_tangent_dist_sq hX hφ hy x hg v hM
  rw [← liftedDirection_dist_sq _ _ _ _ hgnorm] at hs
  have hr := hs.sqrt
  rw [Real.sqrt_sq dist_nonneg] at hr
  apply hr.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact Real.sqrt_sq (div_nonneg dist_nonneg (le_of_lt hh))

end Book

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_Book_BookTangentLimit
attribute [-instance] _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The tangent flat and the point on the other page in the metric ultralimit

In the pointed ultralimit with distances divided by `hₙ`, the points with
coordinates `y + hₙ v` realize a whole Euclidean flat. The points at fraction
`hₙ M` on the geodesic toward `x` realize the point `b_M` in `eq:book-tangent`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Book

open HyperbolicObstruction Filter Set
open scoped Topology RealInnerProductSpace

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (ω : Ultrafilter ℕ) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
  {U : Set E} {φ : E → X} (hφ : ∀ u ∈ U, ∀ z ∈ U, dist (φ u) (φ z) = dist u z)
  {y : E} (hy : U ∈ 𝓝 y)

variable (hX : CATZero X) (x : X) {M : ℝ} (hM : 0 ≤ M)

variable (hω : (ω : Filter ℕ) ≤ atTop) (h₀ : Tendsto s atTop (𝓝 0))

include h₀ in
/-- The representative of a fixed flat direction eventually has the manuscript's
unclamped coordinates. -/
theorem eventually_pageSection (v : E) :
    ∀ᶠ n in atTop, ((pageSection ω hs hφ hy v).val n).val = φ (y + s n • v) := by
  classical
  filter_upwards [eventually_in_patch hy h₀ v] with n hn
  simp [pageSection, hn]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
include h₀ in
/-- The apex representative eventually equals the point at fraction `s n * M`
on the original geodesic. -/
theorem eventually_raySection :
    ∀ᶠ n in atTop, ((raySection (φ := φ) (y := y) ω hs hX x hM).val n).val =
      CATZero.segment hX (φ y) x (s n * M) := by
  classical
  have hscale : Tendsto (fun n ↦ s n * M) atTop (𝓝 0) := by simpa using h₀.mul_const M
  filter_upwards [hscale.eventually_lt_const zero_lt_one] with n hn
  simp [raySection, hn.le]

include h₀ hM in
/-- For a corner of the original patch, its contracted displacement in the
blow-up is represented by the same fractional geodesic construction used for
the apex. This identifies the two descriptions of the sites `A_{h,M}`. -/
theorem eventually_pageSection_segment {z : E} (hz : z ∈ U) :
    ∀ᶠ n in atTop, ((pageSection ω hs hφ hy (M • (z - y))).val n).val =
      CATZero.segment hX (φ y) (φ z) (s n * M) := by
  have hscale : Tendsto (fun n ↦ s n * M) atTop (𝓝 0) := by simpa using h₀.mul_const M
  filter_upwards [eventually_pageSection ω hs hφ hy h₀ (M • (z - y)),
    eventually_in_patch hy h₀ (M • (z - y)), hscale.eventually_lt_const zero_lt_one]
    with n he hin hn
  rw [he]
  let t := s n * M
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg (hs n).le hM, hn.le⟩
  have hcoord : y + s n • M • (z - y) = AffineMap.lineMap y z t := by
    rw [smul_smul, AffineMap.lineMap_apply_module', add_comm]
  apply CATZero.eq_segment_of_dist hX ht
  · rw [hφ y (mem_of_mem_nhds hy) _ hin, hφ y (mem_of_mem_nhds hy) z hz, hcoord,
      dist_left_lineMap, Real.norm_of_nonneg ht.1]
  · rw [hφ _ hin z hz, hφ y (mem_of_mem_nhds hy) z hz, hcoord, dist_comm, dist_right_lineMap,
      Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]

include hω h₀ in
/-- Equation `eq:book-tangent` in the actual pointed metric ultralimit. -/
theorem tangentRayPoint_dist_tangentFlat [CompleteSpace E] {g : E}
    (hg : HasGradientAt (fun u ↦ dist (φ u) x) g y) (v : E) :
    dist (tangentRayPoint (φ := φ) (y := y) ω hs hX x hM) (tangentFlat ω hs hφ hy v) =
      dist (M • liftedDirection g (dist (φ y) x)) (horizontal v) := by
  classical
  apply tendsto_nhds_unique (MetricLimit.tendsto_point_dist _ _)
  have hpos : Tendsto s atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h₀, Eventually.of_forall hs⟩
  have ht := (tendsto_tangent_dist hX hφ hy x hg v hM).comp (hpos.mono_left hω)
  apply ht.congr'
  have hscale : Tendsto (fun n ↦ s n * M) atTop (𝓝 0) := by simpa using h₀.mul_const M
  filter_upwards [hω (eventually_in_patch hy h₀ v), hω (hscale.eventually_lt_const zero_lt_one)]
    with n hv hn
  rw [MetricScale.dist_eq]
  dsimp only [pageSection, raySection, Function.comp_apply]
  rw [ite_eq_left hv, ite_eq_left hn.le, div_eq_inv_mul]

include hω h₀ in
/-- The convex hull of the full flat and the Euclidean point `MX` embeds
isometrically in the rescaled ultralimit, taking the marked sites to their
actual bounded representatives. -/
theorem exists_tangentHull_isometry [CompleteSpace E] {g : E}
    (hg : HasGradientAt (fun u ↦ dist (φ u) x) g y) :
    let A := M • liftedDirection g (dist (φ y) x)
    ∃ F : flatApexHull A.fst A.snd → Blowup ω hs (φ y), Isometry F ∧
      (∀ v, F ⟨horizontal v, flatApexHull_base_mem _ _ v⟩ = tangentFlat ω hs hφ hy v) ∧
      F ⟨A, flatApexHull_apex_mem _ _⟩ = tangentRayPoint (φ := φ) (y := y) ω hs hX x hM := by
  let A := M • liftedDirection g (dist (φ y) x)
  refine cat0_flatApexHull_isometry (isCAT0_of_catZero (blowup_catZero hX ω hs (φ y)))
    (isometry_tangentFlat ω hs hφ hy hω h₀) _ A.fst A.snd ?_ ?_
  · change 0 ≤ M * (dist (φ y) x * Real.sqrt (1 - ‖g‖ ^ 2))
    positivity
  · intro v
    rw [tangentRayPoint_dist_tangentFlat ω hs hφ hy hX x hM hω h₀ hg v]
    change dist A (horizontal v) ^ 2 = _
    rw [WithLp.prod_dist_eq_of_L2, Real.sq_sqrt (by positivity)]
    simp [horizontal]

end Book

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PlacementConvexity
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Consequences of convexity of placed diagonal prices

A finite list of synchronized straight-line interpolations is recorded by its
finite set of endpoint pairs. Duplicates at an occupied site have no effect
on the diagonal price. In a homogeneous flat, the midpoint inequality for
all pairs of vertices implies subadditivity for Minkowski addition.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Pointwise

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- On a homogeneous flat, interpolating a list indexed by the full product of
two vertex sets gives the subadditive inequality for their Minkowski sum. -/
theorem price_add_le_of_jointConvex (δ : Finset E → ℝ) (hjoint : JointlyConvexPrice δ)
    (hscale : ∀ (S : Finset E), S.Nonempty → ∀ r : ℝ, 0 < r →
      δ (S.image (r • ·)) = r * δ S) (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) :
    δ (S + T) ≤ δ S + δ T := by
  let r : ℝ := 1 / 2
  have hr : 0 < r := by norm_num [r]
  have h := hjoint (S ×ˢ T) (hS.product hT) r r hr.le hr.le (by norm_num [r])
  have himage : (S ×ˢ T).image (fun p ↦ r • p.1 + r • p.2) = (S + T).image (r • ·) := by
    simp only [Finset.add_def, Finset.image_image, Function.comp_def, smul_add]
  rw [himage, hscale _ (hS.add hT) r hr, Finset.product_image_fst hT,
    Finset.product_image_snd hS] at h
  dsimp [r] at h
  linarith

omit [Module ℝ E] in
/-- Adding a singleton gives a translate, and adding its negative translates back. -/
theorem price_translate_of_add_le (δ : Finset E → ℝ)
    (hsubadd : ∀ (S T : Finset E), S.Nonempty → T.Nonempty → δ (S + T) ≤ δ S + δ T)
    (hsingle : ∀ x : E, δ {x} = 0) (S : Finset E) (hS : S.Nonempty) (v : E) :
    δ (S + {v}) = δ S := by
  apply le_antisymm
  · simpa [hsingle] using hsubadd S {v} hS (Finset.singleton_nonempty _)
  · have h := hsubadd (S + {v}) {-v} (hS.add (Finset.singleton_nonempty _))
        (Finset.singleton_nonempty _)
    simpa only [add_assoc, Finset.singleton_add_singleton, add_neg_cancel, hsingle, add_zero,
      show ({0} : Finset E) = 0 by rfl] using h

/-- Adjoining a point in the convex hull leaves a monotone, jointly convex
diagonal price unchanged. -/
theorem price_insert_of_mem_convexHull (δ : Finset E → ℝ) (hjoint : JointlyConvexPrice δ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (S : Finset E) (hS : S.Nonempty) {z : E} (hz : z ∈ convexHull ℝ (S : Set E)) :
    δ (insert z S) = δ S := by
  refine le_antisymm (?_ : z ∈ {w : E | δ (insert w S) ≤ δ S})
    (hmono hS (Finset.subset_insert _ _))
  apply convexHull_min (t := {w : E | δ (insert w S) ≤ δ S}) _ _ hz
  · intro x hx
    simp [Finset.insert_eq_of_mem hx]
  · intro x hx y hy a b ha hb hab
    let P := S.image (fun s ↦ (s, s))
    have h := hjoint (insert (x, y) P) (Finset.insert_nonempty _ _) a b ha hb hab
    have hid (s : E) : a • s + b • s = s := by rw [← add_smul, hab, one_smul]
    simp [P, Finset.image_image, Function.comp_def, hid] at h
    change δ (insert (a • x + b • y) S) ≤ δ S
    change δ (insert x S) ≤ δ S at hx
    change δ (insert y S) ≤ δ S at hy
    calc
      _ ≤ a * δ (insert x S) + b * δ (insert y S) := h
      _ ≤ a * δ S + b * δ S := add_le_add
        (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = _ := by rw [← add_mul, hab, one_mul]

/-- Adjoining a finite family of points in the convex hull preserves price. -/
theorem price_union_of_subset_convexHull (δ : Finset E → ℝ) (hjoint : JointlyConvexPrice δ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (S T : Finset E) (hS : S.Nonempty) (hT : (T : Set E) ⊆ convexHull ℝ (S : Set E)) :
    δ (S ∪ T) = δ S := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert z T hz ih =>
    have hzS := hT (Finset.mem_insert_self z T)
    have hT' := fun y (hy : y ∈ T) ↦ hT (Finset.mem_insert_of_mem hy)
    have hsub : (S : Set E) ⊆ ↑(S ∪ T) := Finset.subset_union_left
    rw [Finset.union_insert, price_insert_of_mem_convexHull δ hjoint hmono _
      (hS.mono Finset.subset_union_left) (convexHull_mono hsub hzS), ih hT']

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_TangentPrice
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One-sided tangent prices of convex dilation profiles -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set
open scoped Topology

/-- At the center of a dilation the price vanishes. Nonnegativity then bounds
its increasing secant slopes from below, giving a finite tangent price. -/
theorem exists_tangentPrice {f : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hconv : ConvexOn ℝ (Icc 0 R) f) (hzero : f 0 = 0)
    (hnonneg : ∀ h ∈ Icc 0 R, 0 ≤ f h) :
    ∃ D : ℝ, 0 ≤ D ∧ Tendsto (fun h ↦ f h / h) (𝓝[>] 0) (𝓝 D) := by
  have hm : MonotoneOn (slope f 0) (Ioo 0 R) :=
    (hconv.monotoneOn_slope_gt ⟨le_rfl, hR.le⟩).mono
      (fun _ hh ↦ ⟨Ioo_subset_Icc_self hh, hh.1⟩)
  have hl : 0 ∈ lowerBounds (slope f 0 '' Ioo 0 R) := by
    rintro _ ⟨h, hh, rfl⟩
    simpa only [slope_def_field, hzero, sub_zero] using
      div_nonneg (hnonneg _ (Ioo_subset_Icc_self hh)) hh.1.le
  have hne : (Ioo 0 R).Nonempty := nonempty_Ioo.mpr hR
  refine ⟨_, le_csInf (hne.image _) hl, ?_⟩
  simpa only [slope_fun_def_field, hzero, sub_zero] using
    hm.tendsto_nhdsWithin_Ioo_right hne ⟨0, hl⟩

/-- Dilating the configuration by a positive factor multiplies its tangent
price by the same factor. -/
theorem tangentPrice_rescale {f : ℝ → ℝ} {D t : ℝ}
    (hf : Tendsto (fun h ↦ f h / h) (𝓝[>] 0) (𝓝 D)) (ht : 0 < t) :
    Tendsto (fun h ↦ f (t * h) / h) (𝓝[>] 0) (𝓝 (t * D)) := by
  have hscale : Tendsto (fun h ↦ t * h) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_iff_comap.mpr (comap_mulLeft_nhdsGT_zero ht).ge
  apply ((hf.comp hscale).const_mul t).congr'
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  dsimp
  field_simp

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PatchPrice
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Prices on a Euclidean patch and their infinitesimal limits

The synchronized convexity inequality can be used within a bounded patch.
At an interior point every fixed finite configuration lies in the patch
after a sufficiently small dilation.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter Set
open scoped Classical Topology

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem eventually_patch_image_subset {C : Set E} {y : E} (hy : y ∈ interior C) (S : Finset E) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), (S.image (fun w ↦ y + h • w) : Set E) ⊆ C := by
  have hx (x : E) : Tendsto (fun h : ℝ ↦ y + h • x) (𝓝[>] (0 : ℝ)) (𝓝 y) := by
    have hc : Continuous (fun h : ℝ ↦ y + h • x) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [(eventually_all_finset S).mpr fun x _ ↦ (hx x) (mem_interior_iff_mem_nhds.mp hy)]
    with h hh
  intro z hz
  obtain ⟨x, hx', rfl⟩ := Finset.mem_image.mp hz
  exact hh x hx'

/-- Synchronized interpolation specializes to convexity in the dilation parameter
on any interval for which the dilated sites stay in the patch. -/
theorem JointlyConvexPriceOn.convexOn_dilation {C : Set E} {δ : Finset E → ℝ}
    (hc : JointlyConvexPriceOn C δ) (S : Finset E) (hS : S.Nonempty) (y : E) {I : Set ℝ}
    (hI : Convex ℝ I) (hloc : ∀ t ∈ I, ∀ x ∈ S, y + t • x ∈ C) :
    ConvexOn ℝ I (fun t ↦ δ (S.image (fun x ↦ y + t • x))) := by
  refine ⟨hI, ?_⟩
  intro t ht s hs a b ha hb hab
  let P := S.image (fun x ↦ (y + t • x, y + s • x))
  have hP : ∀ p ∈ P, p.1 ∈ C ∧ p.2 ∈ C := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨hloc t ht x hx, hloc s hs x hx⟩
  have h := hc P (hS.image _) hP a b ha hb hab
  have haff (x : E) : a • (y + t • x) + b • (y + s • x) = y + (a * t + b * s) • x := by
    rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul,
      hab, one_smul, add_smul]
  simpa only [P, Finset.image_image, Function.comp_def, haff, smul_eq_mul] using h

/-- The tangent price exists simultaneously on all finite configurations at an
interior point. Nonnegativity bounds the convex secant slopes from below. -/
theorem exists_tangentPriceAt {C : Set E} {δ : Finset E → ℝ} (hc : JointlyConvexPriceOn C δ)
    {y : E} (hy : y ∈ interior C) (hy0 : δ {y} = 0)
    (hnonneg : ∀ (S : Finset E), S.Nonempty → (S : Set E) ⊆ C → 0 ≤ δ S) :
    ∃ D : Finset E → ℝ, IsTangentPriceAt δ y D := by
  have hex (S : Finset E) (hS : S.Nonempty) :
      ∃ l : ℝ, 0 ≤ l ∧ Tendsto (fun h : ℝ ↦ δ (S.image (fun w ↦ y + h • w)) / h)
        (𝓝[>] 0) (𝓝 l) := by
    obtain ⟨R, hR, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (eventually_patch_image_subset hy S)
    have hI (t : ℝ) (ht : t ∈ Icc 0 R) : (S.image (fun x ↦ y + t • x) : Set E) ⊆ C := by
      rcases ht.1.eq_or_lt with h | h
      · subst t
        simpa [Finset.image_const hS] using interior_subset hy
      · exact hsub ⟨h, ht.2⟩
    apply exists_tangentPrice hR (hc.convexOn_dilation S hS y (convex_Icc _ _)
      (fun t ht x hx ↦ hI t ht (Finset.mem_image_of_mem _ hx)))
    · simpa [Finset.image_const hS] using hy0
    · exact fun t ht ↦ hnonneg _ (hS.image _) (hI t ht)
  refine ⟨fun S ↦ if hS : S.Nonempty then (hex S hS).choose else 0, ?_⟩
  intro S hS
  simpa [hS] using (hex S hS).choose_spec.2

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_EuclideanPrice
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Diagonal price inequalities on an embedded Euclidean patch

These properties are the inputs to the geometric part of the flat
diagonal law. Joint convexity and the metric bounds are only needed within
the embedded patch. Monotonicity and intersecting submodularity are properties
of the price on finite collections of sites.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open scoped Classical

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace DiagonalPriceLawsOn

variable {C : Set E} {δ : Finset E → ℝ} (H : DiagonalPriceLawsOn C δ)

include H

theorem singleton {a : E} (ha : a ∈ C) : δ {a} = 0 := by
  simpa using H.wire a ha a ha

theorem pair {a b : E} (ha : a ∈ C) (hb : b ∈ C) : δ {a,b} = dist a b := by
  exact H.wire a ha b hb

theorem nonneg (S : Finset E) (hS : S.Nonempty) (hSC : (S : Set E) ⊆ C) : 0 ≤ δ S := by
  obtain ⟨x, hx⟩ := hS
  exact (H.singleton (hSC hx)).symm.le.trans (H.monotone (Finset.singleton_subset_iff.mpr hx))

end DiagonalPriceLawsOn

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_ConvexPatch
attribute [-instance] _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering a convex dilation profile from its one-sided slopes -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set Filter
open scoped Topology

private theorem convexPatch_tendsto_increment {f : ℝ → ℝ} {t : ℝ}
    (hconv : ConvexOn ℝ (Icc 0 1) f) (ht : t ∈ Ioo 0 1) :
    Tendsto (fun h ↦ (f (t + h) - f t) / h) (𝓝[>] 0) (𝓝 (derivWithin f (Ioi t) t)) := by
  have hti : t ∈ interior (Icc (0 : ℝ) 1) := by simpa only [interior_Icc] using ht
  have hd := hconv.hasDerivWithinAt_rightDeriv_of_mem_interior hti
  have hshift : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] 0) (𝓝[>] t) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds (x := t)).add
        (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      exact lt_add_of_pos_right t hh
  simpa only [Function.comp_def, slope_def_field, add_sub_cancel_left] using
    ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hd).comp hshift

/-- The last real-variable step of the flat diagonal law. Here `f t` is the price
of the configuration dilated by `t` and `W` is its normalized mean width. -/
theorem convexPatch_price_eq_of_increment_limsup {f : ℝ → ℝ} {W : ℝ}
    (hconv : ConvexOn ℝ (Icc 0 1) f) (hcont : ContinuousOn f (Icc 0 1)) (hzero : f 0 = 0)
    (htangent : Tendsto (fun h ↦ f h / h) (𝓝[>] 0) (𝓝 W))
    (hinc : ∀ t ∈ Ioo 0 1,
      limsup (fun h ↦ (f (t + h) - f t) / h) (𝓝[>] 0) ≤ W) :
    f 1 = W := by
  have hderiv₀ : HasDerivWithinAt f W (Ioi 0) 0 := by
    apply (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).2
    change Tendsto (fun h ↦ slope f 0 h) _ _
    simpa only [slope_def_field, hzero, sub_zero] using htangent
  have hline : EqOn f (fun t ↦ W * t) (Ioo 0 1) := by
    intro t ht
    have hti : t ∈ interior (Icc (0 : ℝ) 1) := by simpa only [interior_Icc] using ht
    have hlim := convexPatch_tendsto_increment hconv ht
    have hupper := hinc t ht
    rw [hlim.limsup_eq] at hupper
    have h₀ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have hlo := hconv.le_slope_of_hasDerivWithinAt_Ioi h₀ (interior_subset hti) ht.1 hderiv₀
    have hhi := (hconv.slope_le_leftDeriv_of_mem_interior h₀ hti ht.1).trans
      ((hconv.leftDeriv_le_rightDeriv_of_mem_interior hti).trans hupper)
    have heq := le_antisymm hhi hlo
    simp only [slope_def_field, hzero, sub_zero] at heq
    exact (div_eq_iff ht.1.ne').mp heq
  have hclosed := hline.of_subset_closure hcont (continuous_const.mul continuous_id).continuousOn
    Ioo_subset_Icc_self (by rw [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)])
  simpa using hclosed (right_mem_Icc.mpr zero_le_one)

/-- Version of the convex patch argument using an eventual epsilon bound for
each interior difference quotient. -/
theorem convexPatch_price_eq_of_eventually_increment_le {f : ℝ → ℝ} {W : ℝ}
    (hconv : ConvexOn ℝ (Icc 0 1) f) (hcont : ContinuousOn f (Icc 0 1)) (hzero : f 0 = 0)
    (htangent : Tendsto (fun h ↦ f h / h) (𝓝[>] 0) (𝓝 W))
    (hinc : ∀ t ∈ Ioo 0 1, ∀ ε > 0,
      ∀ᶠ h in 𝓝[>] (0 : ℝ), (f (t + h) - f t) / h ≤ W + ε) :
    f 1 = W := by
  apply convexPatch_price_eq_of_increment_limsup hconv hcont hzero htangent
  intro t ht
  have hlim := convexPatch_tendsto_increment hconv ht
  rw [hlim.limsup_eq]
  exact le_of_forall_pos_le_add fun ε hε ↦ le_of_tendsto hlim (hinc t ht ε hε)

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PatchIncrement
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounding the price of an insertion by its price on an inner patch -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Classical

/-- Monotonicity extends the one-site inequality to insertions already present in the
larger configuration. -/
theorem price_increment_le_of_subset {α : Type*} (δ : Finset α → ℝ)
    (hmono : ∀ ⦃S T : Finset α⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsub : IntersectingSubmodular δ) {I A : Finset α}
    (hI : I.Nonempty) (hIA : I ⊆ A) (z : α) :
    δ (insert z A) - δ A ≤ δ (insert z I) - δ I := by
  by_cases hz : z ∈ A
  · rw [Finset.insert_eq_of_mem hz, sub_self, sub_nonneg]
    exact hmono hI (Finset.subset_insert z I)
  · exact intersectingSubmodular_iff_diminishingIncrements.mp hsub hI hIA hz

/-- If every point of the patch lies in the convex hull of the configuration,
its insertion cost bounds the insertion cost for the whole configuration. -/
theorem price_increment_le_of_hull_patch {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (δ : Finset E → ℝ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsub : IntersectingSubmodular δ)
    {S P : Finset E}
    (hhull : ∀ T : Finset E, (T : Set E) ⊆ convexHull ℝ (S : Set E) → δ (S ∪ T) = δ S)
    (hP : P.Nonempty)
    (hPS : (P : Set E) ⊆ convexHull ℝ (S : Set E)) (z : E) :
    δ (insert z S) - δ S ≤ δ (insert z P) - δ P := by
  have h := price_increment_le_of_subset δ hmono hsub hP (Finset.subset_union_right (s₁ := S)) z
  rw [hhull P hPS] at h
  exact (sub_le_sub_right (hmono (Finset.insert_nonempty z S)
    (Finset.insert_subset_insert z Finset.subset_union_left)) _).trans h

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_GaussianTies
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniqueness of projections of a finite set in a Gaussian direction -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A tie between two distinct points has Gaussian measure zero, since their
difference gives a one-dimensional projection of positive variance. -/
theorem measure_projection_tie_eq_zero {x y : E} (hxy : x ≠ y) :
    stdGaussian E {u : E | ⟪u, x⟫ = ⟪u, y⟫} = 0 := by
  let L : StrongDual ℝ E := innerSL ℝ (x - y)
  have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have : NullSingletonClass ((stdGaussian E).map L) := by
    rw [IsGaussian.map_eq_gaussianReal]
    apply nullSingletonClass_gaussianReal
    rw [variance_dual_stdGaussian, ne_eq, Real.toNNReal_eq_zero, not_le]
    simpa only [L, innerSL_apply_norm] using sq_pos_of_pos hnorm
  have hzero := measure_singleton (μ := (stdGaussian E).map L) (0 : ℝ)
  rw [Measure.map_apply L.continuous.measurable (measurableSet_singleton _)] at hzero
  convert hzero using 2
  all_goals try with_reducible_and_instances rfl
  ext u
  change ⟪u, x⟫ = ⟪u, y⟫ ↔ ⟪x - y, u⟫ = 0
  rw [real_inner_comm u (x - y), inner_sub_right, sub_eq_zero]

/-- Almost every Gaussian direction separates every pair in a finite point set. -/
theorem ae_no_ties (S : Finset E) :
    ∀ᵐ u ∂stdGaussian E, ∀ x ∈ S, ∀ y ∈ S, ⟪u, x⟫ = ⟪u, y⟫ → x = y := by
  apply (ae_ball_iff S.countable_toSet).2
  intro x _
  apply (ae_ball_iff S.countable_toSet).2
  intro y _
  by_cases hxy : x = y
  · exact Filter.Eventually.of_forall fun _ _ ↦ hxy
  have h : ∀ᵐ u ∂stdGaussian E, ⟪u, x⟫ ≠ ⟪u, y⟫ := by
    simpa only [ae_iff, not_not] using measure_projection_tie_eq_zero hxy
  filter_upwards [h] with u hu heq using False.elim (hu heq)

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_WidthPartition
attribute [-instance] _root_.OAI.SphericalPerceptronFreeEnergy.instIsProbabilityMeasureRadialSpaceCanonicalRadialMassOfNatReal _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Splitting mean width over the maximizing sites

The normal cones cover all directions and have Gaussian-null pairwise overlaps.
This yields the sum of the marginal integrals at the end of the flat diagonal law.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem mem_normalConeAtZero_centeredSites (S : Finset E) (v u : E) :
    u ∈ normalConeAtZero (centeredSites S v) ↔ ∀ w ∈ S, ⟪u, w⟫ ≤ ⟪u, v⟫ := by
  simp [normalConeAtZero, centeredSites, inner_sub_right]

theorem sum_normalCone_indicators {S : Finset E} (h0 : 0 ∈ S) (u : E)
    (htie : ∀ x ∈ S, ∀ y ∈ S, ⟪u, x⟫ = ⟪u, y⟫ → x = y) :
    ∑ v ∈ S, (normalConeAtZero (centeredSites S v)).indicator (fun g ↦ max ⟪g, v⟫ 0) u =
      support S ⟨0, h0⟩ u := by
  obtain ⟨v, hv, hmax⟩ := Finset.exists_mem_eq_sup' (s := S) ⟨0, h0⟩ (fun x ↦ ⟪u, x⟫)
  change support S ⟨0, h0⟩ u = ⟪u, v⟫ at hmax
  have hu : ∀ w ∈ S, ⟪u, w⟫ ≤ ⟪u, v⟫ := fun w hw ↦
    (S.le_sup' (fun x ↦ ⟪u, x⟫) hw).trans_eq hmax
  rw [Finset.sum_eq_single_of_mem v hv]
  · rw [Set.indicator_of_mem ((mem_normalConeAtZero_centeredSites S v u).mpr hu)]
    exact (max_eq_left ((support_nonneg_of_zero_mem h0 u).trans_eq hmax)).trans hmax.symm
  · intro w hw hne
    apply Set.indicator_of_notMem
    intro h
    have hle := (mem_normalConeAtZero_centeredSites S w u).mp h v hv
    exact hne (htie w hw v hv (le_antisymm (hu w hw) hle))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Summing over all original sites gives the width exactly when the origin is
among the sites. The Gaussian hyperplanes on which the maximizer ties are null. -/
theorem sum_normalCone_marginals {S : Finset E} (h0 : 0 ∈ S) :
    ∑ v ∈ S, Real.sqrt (2 * Real.pi) *
      ∫ u in normalConeAtZero (centeredSites S v), max ⟪u, v⟫ 0 ∂stdGaussian E =
      meanWidth S ⟨0, h0⟩ := by
  rw [← Finset.mul_sum]
  unfold meanWidth
  congr 1
  simp_rw [← integral_indicator (measurableSet_normalConeAtZero _)]
  rw [← integral_finsetSum]
  · exact integral_congr_ae ((ae_no_ties S).mono fun u hu ↦ sum_normalCone_indicators h0 u hu)
  · intro v _
    exact ((IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const (𝕜 := ℝ) v |>.sup
      (integrable_const 0)).indicator (measurableSet_normalConeAtZero _)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_LocalPatch
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local comparison at a site of a convex Euclidean patch

To estimate the increment when a new site separates from an old one, shrink
the configuration about the old site. The contracted points lie in its convex
hull. On dividing by the step size, the prices of the contracted configurations
converge to the tangent mean widths. Taking the dilation to infinity isolates
the directions that support the original site.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (δ : Finset E → ℝ)
  (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
  (hsub : IntersectingSubmodular δ)
  {S : Finset E}
  (hhull : ∀ T : Finset E, (T : Set E) ⊆ convexHull ℝ (S : Set E) →
    δ (S ∪ T) = δ S)

include hmono hsub hhull

omit [BorelSpace E] in
/-- At a fixed dilation `M`, the price increment at a site is bounded to
first order by the width increment of the centered dilate. -/
theorem eventually_price_increment_div_le_dilated {y : E} (hy : y ∈ S) (v : E)
    (htangent : HasTangentMeanWidth δ y) {M : ℝ} (hM : 0 < M) {ε : ℝ} (hε : 0 < ε) :
    let U := (centeredSites S y).image (M • ·)
    ∀ᶠ h in 𝓝[>] (0 : ℝ), (δ (insert (y + h • v) S) - δ S) / h ≤
      meanWidth (insert v U) (Finset.insert_nonempty _ _) -
      meanWidth U ((Finset.Nonempty.image (⟨y, hy⟩ : S.Nonempty) _).image _) + ε := by
  let U := (centeredSites S y).image (M • ·)
  have hU : U.Nonempty := (Finset.Nonempty.image (⟨y, hy⟩ : S.Nonempty) _).image _
  have hlim := (htangent (insert v U) (Finset.insert_nonempty _ _)).sub (htangent U hU)
  have happ := hlim.eventually_lt_const (lt_add_of_pos_right _ hε)
  filter_upwards [Ioo_mem_nhdsGT (one_div_pos.mpr hM), happ] with h hh hbound
  let P := U.image (fun w ↦ y + h • w)
  have hPS : (P : Set E) ⊆ convexHull ℝ (S : Set E) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨w, hw, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
    rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
    rw [smul_smul]
    apply segment_subset_convexHull (s := (S : Set E)) hy ha
    rw [segment_eq_image']
    exact Set.mem_image_of_mem _ ⟨mul_nonneg hh.1.le hM.le, ((lt_div_iff₀ hM).mp hh.2).le⟩
  have hinc := price_increment_le_of_hull_patch δ hmono hsub hhull (hU.image _) hPS
    (y + h • v)
  simp only [Finset.image_insert, ← sub_div] at hbound
  exact (div_le_div_of_nonneg_right hinc hh.1.le).trans hbound.le

/-- Upper right marginal price at a site in terms of the positive part of the
motion projected onto directions supporting that site. -/
theorem eventually_price_increment_div_le_normalCone {y : E} (hy : y ∈ S)
    (v : E) (htangent : HasTangentMeanWidth δ y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), (δ (insert (y + h • v) S) - δ S) / h ≤
      Real.sqrt (2 * Real.pi) *
        (∫ u in normalConeAtZero (centeredSites S y), max ⟪u, v⟫ 0 ∂stdGaussian E) + ε := by
  have h0 : 0 ∈ centeredSites S y := Finset.mem_image.mpr ⟨y, hy, sub_self y⟩
  have hlim := tendsto_meanWidth_insert_smul_sub h0 v
  have happ := hlim.eventually_lt_const (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨M, hM, hnear⟩ := ((eventually_gt_atTop (0 : ℝ)).and happ).exists
  filter_upwards [eventually_price_increment_div_le_dilated δ hmono hsub hhull hy v htangent
    hM (half_pos hε)] with h hbound
  linarith

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_FlatPatch
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Passing from interior tangent prices to the price of a Euclidean patch

At a positive dilation, the marginal bound at each occupied site involves its
normal cone. These cones partition the Gaussian directions up to null sets.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Dilation about the origin preserves the normal cone at the corresponding site. -/
theorem normalConeAtZero_centeredSites_smul (S : Finset E) (v : E) {t : ℝ} (ht : 0 < t) :
    normalConeAtZero (centeredSites (S.image (t • ·)) (t • v)) =
      normalConeAtZero (centeredSites S v) := by
  ext u
  simp [mem_normalConeAtZero_centeredSites, real_inner_smul_right, ht]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The collective dilation increment is at most the sum of the individual
normal-cone marginals, even when several of the new sites coincide. -/
private theorem eventually_dilation_increment_div_le
    (δ : Finset E → ℝ) (hmono : Monotone δ) (hsub : IntersectingSubmodular δ)
    {S : Finset E} (h0 : 0 ∈ S) (t : ℝ)
    (hlocal : ∀ v ∈ S, ∀ ε > (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (δ (insert (t • v + h • v) (S.image (t • ·))) - δ (S.image (t • ·))) / h ≤
        marginal S v + ε) :
    ∀ ε > (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (δ (S.image ((t + h) • ·)) - δ (S.image (t • ·))) / h ≤ meanWidth S ⟨0, h0⟩ + ε := by
  intro ε hε
  have hS : S.Nonempty := ⟨0, h0⟩
  have hcard : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  filter_upwards [self_mem_nhdsWithin, (eventually_all_finset S).mpr
    (fun v hv ↦ hlocal v hv (ε / S.card) (div_pos hε hcard))]
    with h (hh : 0 < h) hbound
  have hc := conditioning_image_le hmono hsub (hS.image (t • ·)) S ((t + h) • ·)
  calc
    _ ≤ (∑ v ∈ S, (δ (insert ((t + h) • v) (S.image (t • ·))) - δ (S.image (t • ·)))) / h :=
      div_le_div_of_nonneg_right (by linarith only [hc]) hh.le
    _ = ∑ v ∈ S, (δ (insert (t • v + h • v) (S.image (t • ·))) -
        δ (S.image (t • ·))) / h := by rw [Finset.sum_div]; simp_rw [add_smul]
    _ ≤ ∑ v ∈ S, (marginal S v + ε / S.card) := Finset.sum_le_sum hbound
    _ = meanWidth S ⟨0, h0⟩ + ε := by
      rw [Finset.sum_add_distrib, show ∑ v ∈ S, marginal S v = meanWidth S ⟨0, h0⟩ from
        sum_normalCone_marginals h0, Finset.sum_const, nsmul_eq_mul]
      field_simp

/-- The patch reduction of the flat diagonal law. Translate a relative interior
site to the origin and include it in `S`. The tangent hypothesis is used only at
strictly interior dilations of its vertices. The hull condition concerns the
dilated configurations inside the given patch. -/
theorem flatDiagonalLaw_of_tangentMeanWidth
    (δ : Finset E → ℝ) (hmono : Monotone δ) (hsub : IntersectingSubmodular δ)
    {S : Finset E} (h0 : 0 ∈ S) (hzero : δ {0} = 0)
    (hhull : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ T : Finset E,
      (T : Set E) ⊆ convexHull ℝ (S.image (t • ·) : Set E) →
      δ (S.image (t • ·) ∪ T) = δ (S.image (t • ·)))
    (hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ δ (S.image (t • ·))))
    (hcont : ContinuousOn (fun t : ℝ ↦ δ (S.image (t • ·))) (Icc 0 1))
    (htan : ∀ t ∈ Ico (0 : ℝ) 1, ∀ v ∈ S, HasTangentMeanWidth δ (t • v)) :
    δ S = meanWidth S ⟨0, h0⟩ := by
  have hS : S.Nonempty := ⟨0, h0⟩
  have htan₀ : HasTangentMeanWidth δ 0 := by simpa using htan 0 ⟨le_rfl, zero_lt_one⟩ 0 h0
  have h := convexPatch_price_eq_of_eventually_increment_le hconv hcont
    (by simpa [Finset.image_const hS] using hzero) (by simpa using htan₀ S hS) ?_
  · simpa using h
  · intro t ht
    apply eventually_dilation_increment_div_le δ hmono hsub h0 t
    intro v hv ε hε
    have hy := Finset.mem_image_of_mem (t • ·) hv
    have hlocal := eventually_price_increment_div_le_normalCone δ
      (fun _ _ _ h ↦ hmono h) hsub (hhull t ht) hy v
      (htan t ⟨ht.1.le, ht.2⟩ v hv) hε
    simpa only [marginal, normalConeAtZero_centeredSites_smul S v ht.1] using hlocal

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PriceContinuity
attribute [-instance] _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform support bounds control polytope prices

A fixed polytope containing the unit ball absorbs errors in support values.
Separation of a point from a finite convex hull detects inclusion by testing
against unit vectors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open scoped RealInnerProductSpace Classical Pointwise
open Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem mem_hull_of_forall_unit (T : Finset E) (hT : T.Nonempty) (x : E)
    (h : ∀ u : E, ‖u‖ = 1 → ∃ y ∈ convexHull ℝ (T : Set E), ⟪u, x⟫ ≤ ⟪u, y⟫) :
    x ∈ convexHull ℝ (T : Set E) := by
  by_contra hx
  obtain ⟨f, c, hf, hfx⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (T.finite_toSet.isClosed_convexHull ℝ) hx
  let w := (InnerProductSpace.toDual ℝ E).symm f
  have hw (y : E) : ⟪w, y⟫ = f y := InnerProductSpace.toDual_symm_apply
  have hpos : 0 < ‖w‖ := by
    by_contra! hn
    have hw0 := norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
    have hz (y : E) : f y = 0 := by simpa [hw0] using (hw y).symm
    obtain ⟨t, ht⟩ := hT
    exact (lt_irrefl (0 : ℝ)) (by simpa [hz] using (hf t (subset_convexHull ℝ _ ht)).trans hfx)
  obtain ⟨y, hy, hxy⟩ := h (‖w‖⁻¹ • w) (by simp [norm_smul, hpos.ne'])
  simp only [real_inner_smul_left, hw] at hxy
  exact (not_le.mpr ((hf y hy).trans hfx)) (le_of_mul_le_mul_left hxy (inv_pos.mpr hpos))

private theorem subset_hull_add_of_support_le (S T Q : Finset E) (hS : S.Nonempty)
    (hT : T.Nonempty) (hQ : Q.Nonempty)
    (hball : closedBall (0 : E) 1 ⊆ convexHull ℝ (Q : Set E))
    (ε : ℝ)
    (h : ∀ u ∈ sphere (0 : E) 1, support S hS u ≤ support T hT u + ε) :
    (S : Set E) ⊆ convexHull ℝ ((T + Q.image (ε • ·) : Finset E) : Set E) := by
  intro x hx
  apply mem_hull_of_forall_unit _ (hT.add (hQ.image _))
  intro u hu
  have hus : u ∈ sphere (0 : E) 1 := by simpa using hu
  obtain ⟨y, hy, hsup⟩ := T.exists_mem_eq_sup' hT (fun y ↦ ⟪u, y⟫)
  refine ⟨y + ε • u, ?_, ?_⟩
  · rw [Finset.coe_add, Finset.coe_image, convexHull_add]
    have hscale : ε • u ∈ convexHull ℝ ((fun y : E ↦ ε • y) '' (Q : Set E)) := by
      change ε • u ∈ convexHull ℝ (ε • (Q : Set E))
      rw [convexHull_smul]
      exact Set.smul_mem_smul_set (hball (sphere_subset_closedBall hus))
    exact Set.add_mem_add (subset_convexHull ℝ (T : Set E) hy) hscale
  · have hl : ⟪u, x⟫ ≤ support S hS u := S.le_sup' _ hx
    have hr : support T hT u = ⟪u, y⟫ := hsup
    simpa only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu,
      one_pow, mul_one, hr] using hl.trans (h u hus)

/-- Uniform support approximation on the unit sphere bounds the price error by
the same error times the price of a fixed polytope containing the unit ball. -/
theorem exists_price_lipschitz_of_jointConvex (δ : Finset E → ℝ)
    (hjoint : JointlyConvexPrice δ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hscale : ∀ (S : Finset E), S.Nonempty → ∀ r : ℝ, 0 < r →
      δ (S.image (r • ·)) = r * δ S) :
    ∃ C : ℝ, ∀ ε > 0, ∀ S T : Finset E, ∀ hS : S.Nonempty, ∀ hT : T.Nonempty,
      (∀ u ∈ sphere (0 : E) 1, |support S hS u - support T hT u| ≤ ε) →
          |δ S - δ T| ≤ C * ε := by
  obtain ⟨Q, hQball, _⟩ := (convex_closedBall (0 : E) 1).exists_subset_interior_convexHull_finset_of_isCompact
    (isCompact_closedBall _ _) (t := Set.univ) Filter.univ_mem
  have hball := hQball.trans interior_subset
  have hQ : Q.Nonempty := by
    by_contra! h
    subst Q
    simpa using hball (show (0 : E) ∈ closedBall 0 1 by simp)
  refine ⟨δ Q, ?_⟩
  intro ε he S T hS hT h
  have hdir (A B : Finset E) (hA : A.Nonempty) (hB : B.Nonempty)
      (hAB : ∀ u ∈ sphere (0 : E) 1, support A hA u ≤ support B hB u + ε) :
      δ A ≤ δ B + ε * δ Q := by
    let P := B + Q.image (ε • ·)
    have hP : P.Nonempty := hB.add (hQ.image _)
    have hsub := subset_hull_add_of_support_le A B Q hA hB hQ hball ε hAB
    calc
      δ A ≤ δ (P ∪ A) := hmono hA Finset.subset_union_right
      _ = δ P := price_union_of_subset_convexHull δ hjoint hmono P A hP hsub
      _ ≤ δ B + δ (Q.image (ε • ·)) := price_add_le_of_jointConvex δ hjoint hscale
        B _ hB (hQ.image _)
      _ = _ := by rw [hscale Q hQ ε he]
  have hST := hdir S T hS hT (fun u hu ↦ by linarith [(abs_le.mp (h u hu)).2])
  have hTS := hdir T S hT hS (fun u hu ↦ by linarith [(abs_le.mp (h u hu)).1])
  rw [mul_comm]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_SegmentAdditivity
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Adding a segment to a polytope

The homogeneous-flat part of the flat diagonal law glues together translated
vertex lists along the direction of a segment. Intersecting submodularity
controls the price of every successive translate.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [DecidableEq E]

private theorem subset_translates (S : Finset E) (v : E) (n : ℕ) :
    S ⊆ translates S v n := by
  cases n with
  | zero => rfl
  | succ n => exact Finset.subset_union_left

private theorem mem_lastTranslate {S : Finset E} {x : E} (hx : x ∈ S) (v : E) (n : ℕ) :
    x + n • v ∈ translates S v n := by
  induction n with
  | zero => simpa [translates] using hx
  | succ n ih =>
    apply Finset.mem_union_right
    rw [succ_nsmul, ← add_assoc]
    exact Finset.add_mem_add ih (Finset.mem_singleton_self _)

private theorem price_translates_le (δ : Finset E → ℝ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (htrans : ∀ (S : Finset E), S.Nonempty → ∀ v : E, δ (S + {v}) = δ S)
    (hsubmod : IntersectingSubmodular δ) (S : Finset E) (hS : S.Nonempty) (v : E) (n : ℕ) :
    δ (translates S v n) ≤ δ S + n * (δ (S ∪ (S + {v})) - δ S) := by
  induction n with
  | zero => simp [translates]
  | succ n ih =>
    let P := translates S v n
    have hSP : S ⊆ P := subset_translates S v n
    have hP := hS.mono hSP
    let X := P + {v}
    let B := S ∪ (S + {v})
    have hSX : S + {v} ⊆ X := Finset.add_subset_add_right hSP
    have hSB : S + {v} ⊆ B := Finset.subset_union_right
    have hSI : S + {v} ⊆ X ∩ B := Finset.subset_inter hSX hSB
    have hS' : (S + {v}).Nonempty := hS.add (Finset.singleton_nonempty _)
    have hU : X ∪ B = translates S v (n+1) := by
      change X ∪ (S ∪ (S + {v})) = S ∪ X
      ext x
      simp only [Finset.mem_union]
      grind
    have hstep := hsubmod (A := X) (B := B) (hS'.mono hSI)
    have hinter := hmono hS' hSI
    have hX : δ X = δ P := htrans P hP v
    rw [hU, hX] at hstep
    rw [htrans S hS v] at hinter
    dsimp [B, P] at hstep
    push_cast
    linarith

variable [NormedSpace ℝ E]

/-- For a translation-invariant, monotone, intersecting-submodular price which is
subadditive for Minkowski addition and agrees with distance on pairs, adding
a segment of displacement `v` increases the price by exactly `‖v‖`. -/
theorem price_add_segment (δ : Finset E → ℝ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (htrans : ∀ (S : Finset E), S.Nonempty → ∀ v : E, δ (S + {v}) = δ S)
    (hsubmod : IntersectingSubmodular δ)
    (hsubadd : ∀ (S T : Finset E), S.Nonempty → T.Nonempty → δ (S + T) ≤ δ S + δ T)
    (hpair : ∀ x y : E, δ {x, y} = dist x y)
    (S : Finset E) (hS : S.Nonempty) (v : E) :
    δ (S + {0, v}) = δ S + ‖v‖ := by
  have hseg : S + {0, v} = S ∪ (S + {v}) := by
    rw [show ({0, v} : Finset E) = {0} ∪ {v} by simp, Finset.add_union]
    change S + 0 ∪ (S + {v}) = _
    rw [add_zero]
  apply le_antisymm
  · simpa [hpair] using hsubadd S {0, v} hS (Finset.insert_nonempty _ _)
  rw [hseg]
  obtain ⟨x, hx⟩ := hS
  by_contra! hlt
  have hgap : 0 < ‖v‖ - (δ (S ∪ (S + {v})) - δ S) := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (δ S / (‖v‖ - (δ (S ∪ (S + {v})) - δ S)))
  have hlarge := (div_lt_iff₀ hgap).mp hn
  have hupper := price_translates_le δ hmono htrans hsubmod S ⟨x, hx⟩ v n
  have hmem : ({x, x + n • v} : Finset E) ⊆ translates S v n := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨subset_translates S v n hx, mem_lastTranslate hx v n⟩
  have hlower := hmono (Finset.insert_nonempty _ _) hmem
  rw [hpair, dist_eq_norm', add_sub_cancel_left, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul,
    Real.norm_natCast] at hlower
  linarith

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_TriangleAdditivity
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Adding a triangle to a polytope

Adding a triangle and then its negative has the same effect as adding the
segments along its three oriented edges. Segment additivity and the planar
triangle law therefore force additivity upon just the first addition.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [DecidableEq E]

/-- Differences of triangle vertices are precisely the subset sums of the three
oriented edge vectors. The identity also holds for degenerate triangles. -/
theorem triangle_add_neg_eq_segments (x y z : E) :
    ({x, y, z} : Finset E) + {-x, -y, -z} =
      ({0, y - x} : Finset E) + {0, z - y} + {0, x - z} := by
  ext t
  simp only [Finset.mem_add, Finset.mem_insert, Finset.mem_singleton,
    exists_eq_or_imp, exists_eq_left, zero_add, add_zero]
  simp only [or_and_right, exists_or, exists_eq_left']
  abel_nf
  tauto

/-- For a subadditive price with exact segment additivity and the planar triangle
law, Minkowski addition of a triangle is exactly additive. -/
theorem price_add_triangle (δ : Finset E → ℝ)
    (hsubadd : ∀ (S T : Finset E), S.Nonempty → T.Nonempty → δ (S + T) ≤ δ S + δ T)
    (hsegment : ∀ (S : Finset E), S.Nonempty → ∀ v : E, δ (S + {0, v}) = δ S + ‖v‖)
    (htriangle : ∀ x y z : E, δ {x, y, z} = (dist x y + dist y z + dist z x) / 2)
    (S : Finset E) (hS : S.Nonempty) (x y z : E) :
    δ (S + {x, y, z}) = δ S + δ {x, y, z} := by
  let T : Finset E := {x, y, z}
  let U : Finset E := {-x, -y, -z}
  have hT : T.Nonempty := Finset.insert_nonempty _ _
  have hU : U.Nonempty := Finset.insert_nonempty _ _
  have hsum : δ ((S + T) + U) = δ S + (dist x y + dist y z + dist z x) := by
    rw [add_assoc, triangle_add_neg_eq_segments, ← add_assoc, ← add_assoc]
    repeat rw [hsegment _ _ _]
    · simp only [dist_eq_norm']
      ring
    all_goals repeat first | apply Finset.Nonempty.add | exact Finset.insert_nonempty _ _ | exact hS
  have h₂ := hsubadd (S + T) U (hS.add hT) hU
  rw [hsum] at h₂
  have hpriceT := htriangle x y z
  have hpriceU := htriangle (-x) (-y) (-z)
  simp only [dist_neg_neg] at hpriceU
  change δ (S + T) = δ S + δ T
  change δ T = _ at hpriceT
  change δ U = _ at hpriceU
  exact le_antisymm (hsubadd S T hS hT) (by linarith)

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_RieszSplit
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Decomposition of a real continuous functional into positive functionals -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

private theorem norm_sup_zero_add_le (f g : C(X, ℝ)) :
    ‖(f + g) ⊔ 0‖ ≤ ‖f ⊔ 0‖ + ‖g ⊔ 0‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro x
  change |max (f x + g x) 0| ≤ _
  rw [abs_of_nonneg (le_max_right _ _)]
  apply max_le
  · have hf := (f ⊔ 0).apply_le_norm x
    have hg := (g ⊔ 0).apply_le_norm x
    change max (f x) 0 ≤ _ at hf
    change max (g x) 0 ≤ _ at hg
    exact add_le_add ((le_max_left _ _).trans hf) ((le_max_left _ _).trans hg)
  · positivity

private theorem norm_sup_zero_smul (c : ℝ) (hc : 0 ≤ c) (f : C(X, ℝ)) :
    ‖(c • f) ⊔ 0‖ = c * ‖f ⊔ 0‖ := by
  have h : (c • f) ⊔ 0 = c • (f ⊔ 0) := by
    ext x
    change max (c * f x) 0 = c * max (f x) 0
    rw [mul_max_of_nonneg _ _ hc, mul_zero]
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]

private theorem norm_le_parts (f : C(X, ℝ)) : ‖f‖ ≤ ‖f ⊔ 0‖ + ‖(-f) ⊔ 0‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro x
  have hf := (f ⊔ 0).apply_le_norm x
  have hn := ((-f) ⊔ 0).apply_le_norm x
  change max (f x) 0 ≤ _ at hf
  change max (-f x) 0 ≤ _ at hn
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [le_max_left (-f x) 0, norm_nonneg (f ⊔ 0)]
  · linarith [le_max_left (f x) 0, norm_nonneg ((-f) ⊔ 0)]

/-- Every real continuous functional on continuous functions on a compact space
is the difference of two positive linear maps. -/
theorem exists_positiveLinearMap_sub (L : C(X, ℝ) →L[ℝ] ℝ) :
    ∃ P N : C(X, ℝ) →ₚ[ℝ] ℝ, ∀ f, L f = P f - N f := by
  let D : Submodule ℝ (C(X, ℝ) × C(X, ℝ)) :=
    { carrier := {p | p.1 = p.2}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb ↦ congrArg₂ (· + ·) ha hb
      smul_mem' := fun c _ ha ↦ congrArg (c • ·) ha }
  let F : (C(X, ℝ) × C(X, ℝ)) →ₗ.[ℝ] ℝ :=
    ⟨D, L.toLinearMap.comp ((LinearMap.fst ℝ _ _).comp D.subtype)⟩
  let B (p : C(X, ℝ) × C(X, ℝ)) := ‖L‖ * (‖p.1 ⊔ 0‖ + ‖(-p.2) ⊔ 0‖)
  obtain ⟨G, hdiag, hG⟩ := exists_extension_of_le_sublinear F B
    (by
      intro c hc p
      change ‖L‖ * (‖(c • p.1) ⊔ 0‖ + ‖(-(c • p.2)) ⊔ 0‖) = c * B p
      rw [← smul_neg, norm_sup_zero_smul c hc.le, norm_sup_zero_smul c hc.le]
      dsimp [B]
      ring)
    (by
      intro p q
      change ‖L‖ * (‖(p.1 + q.1) ⊔ 0‖ + ‖(-(p.2 + q.2)) ⊔ 0‖) ≤ B p + B q
      rw [neg_add]
      dsimp [B]
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ L.opNorm_nonneg
      linarith [norm_sup_zero_add_le p.1 q.1, norm_sup_zero_add_le (-p.2) (-q.2)])
    (by
      intro p
      have hp : p.val.1 = p.val.2 := p.property
      change L p.val.1 ≤ ‖L‖ * (‖p.val.1 ⊔ 0‖ + ‖(-p.val.2) ⊔ 0‖)
      rw [← hp]
      exact (le_abs_self _).trans <| (L.le_opNorm _).trans <|
        mul_le_mul_of_nonneg_left (norm_le_parts _) L.opNorm_nonneg)
  let P := G.comp (LinearMap.inl ℝ C(X, ℝ) C(X, ℝ))
  let N := -G.comp (LinearMap.inr ℝ C(X, ℝ) C(X, ℝ))
  have hP (f : C(X, ℝ)) (hf : 0 ≤ f) : 0 ≤ P f := by
    have h := hG (-f, 0)
    have hf' : -f ≤ 0 := fun x ↦ neg_nonpos.mpr (hf x)
    have hneg : (-f, (0 : C(X, ℝ))) = -(f, 0) := by simp
    have hbound : B (-f, 0) = 0 := by simp [B, sup_eq_right.mpr hf']
    rw [hbound, hneg, map_neg, neg_nonpos] at h
    exact h
  have hN (f : C(X, ℝ)) (hf : 0 ≤ f) : 0 ≤ N f := by
    have h := hG (0, f)
    have hf' : -f ≤ 0 := fun x ↦ neg_nonpos.mpr (hf x)
    simpa [B, sup_eq_right.mpr hf', N] using h
  refine ⟨{ P with monotone' := fun a b h ↦ ?_ }, { N with monotone' := fun a b h ↦ ?_ }, ?_⟩
  · simpa using hP (b - a) (fun x ↦ sub_nonneg.mpr (h x))
  · simpa using hN (b - a) (fun x ↦ sub_nonneg.mpr (h x))
  · intro f
    have h := (hdiag ⟨(f, f), rfl⟩).symm
    change L f = G (f, 0) - -G (0, f)
    change L f = G (f, f) at h
    rw [h, sub_neg_eq_add, ← map_add]
    simp

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_IntervalMoments
attribute [-instance] _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Moment determinacy for measures concentrated on a bounded interval -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

/-- Two finite measures concentrated on a bounded interval and having equal moments
in every natural degree are equal. -/
theorem measure_eq_of_moments_of_mem_Icc {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {a b : ℝ} (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b)
    (hν : ∀ᵐ x ∂ν, x ∈ Icc a b)
    (hm : ∀ n : ℕ, (∫ x, x ^ n ∂μ) = ∫ x, x ^ n ∂ν) : μ = ν := by
  have hdom (ξ : Measure ℝ) [IsFiniteMeasure ξ] (hξ : ∀ᵐ x ∂ξ, x ∈ Icc a b) :
      integrableExpSet id ξ = univ :=
    eq_univ_of_forall fun _ ↦ integrable_exp_mul_of_mem_Icc aemeasurable_id hξ
  have hhol (ξ : Measure ℝ) [IsFiniteMeasure ξ] (hξ : ∀ᵐ x ∂ξ, x ∈ Icc a b) :
      AnalyticOnNhd ℂ (complexMGF id ξ) univ := by
    simpa [hdom ξ hξ] using (analyticOnNhd_complexMGF (X := id) (μ := ξ))
  have hder (ξ : Measure ℝ) [IsFiniteMeasure ξ] (hξ : ∀ᵐ x ∂ξ, x ∈ Icc a b) (n : ℕ) :
      iteratedDeriv n (complexMGF id ξ) 0 = ((∫ x, x ^ n ∂ξ : ℝ) : ℂ) := by
    rw [iteratedDeriv_complexMGF (by simp [hdom ξ hξ])]
    simp only [id_eq, zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_pow,
      integral_complex_ofReal]
  apply Measure.ext_of_complexMGF_id_eq
  apply (hhol μ hμ).eq_of_eventuallyEq (hhol ν hν) (z₀ := 0)
  have hμseries := ((hhol μ hμ) 0 (mem_univ _)).hasFPowerSeriesAt
  have hνseries := ((hhol ν hν) 0 (mem_univ _)).hasFPowerSeriesAt
  simp_rw [hder μ hμ, hm] at hμseries
  simp_rw [hder ν hν] at hνseries
  filter_upwards [hμseries.eventually_hasSum_sub, hνseries.eventually_hasSum_sub] with z hz hz'
  exact hz.unique hz'

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_SphereProjections
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Determining a sphere measure from half-line projections -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory Metric Set
open scoped InnerProductSpace

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "S" => sphere (0 : E) 1

/-- The projected laws on closed negative hemispheres determine a finite sphere measure.
The opposite direction recovers the positive hemisphere. -/
theorem sphereMeasure_eq_of_negative_projection (ξ η : Measure S)
    [IsFiniteMeasure ξ] [IsFiniteMeasure η]
    (h : ∀ z : E, (ξ.restrict {x : S | ⟪(x : E), z⟫_ℝ ≤ 0}).map (fun x : S ↦ ⟪(x : E), z⟫_ℝ)
      = (η.restrict {x : S | ⟪(x : E), z⟫_ℝ ≤ 0}).map (fun x : S ↦ ⟪(x : E), z⟫_ℝ)) :
    ξ = η := by
  let p (z : E) (x : S) := ⟪(x : E), z⟫_ℝ
  have hp (z : E) : Measurable (p z) := (continuous_subtype_val.inner continuous_const).measurable
  have hneg (z : E) : (ξ.map (p z)).restrict (Iic 0) = (η.map (p z)).restrict (Iic 0) := by
    rw [Measure.restrict_map (hp z) measurableSet_Iic, Measure.restrict_map (hp z) measurableSet_Iic]
    simpa [p, preimage, Iic] using h z
  have hpos (z : E) : (ξ.map (p z)).restrict (Ici 0) = (η.map (p z)).restrict (Ici 0) := by
    have H := congrArg (Measure.map (fun t : ℝ ↦ -t)) (h (-z))
    rw [Measure.map_map measurable_neg (hp (-z)), Measure.map_map measurable_neg (hp (-z))] at H
    rw [Measure.restrict_map (hp z) measurableSet_Ici, Measure.restrict_map (hp z) measurableSet_Ici]
    simpa [p, Function.comp_def, preimage, Ici] using H
  have hproj (z : E) : ξ.map (p z) = η.map (p z) := by
    have H := Measure.restrict_union_congr.mpr ⟨hneg z, hpos z⟩
    simpa using H
  apply (MeasurableEmbedding.subtype_coe (isClosed_sphere (x := (0 : E)) (ε := 1)).measurableSet).map_injective
  apply Measure.ext_of_charFun
  funext z
  rw [ProbabilityTheory.charFun_map_eq_charFun_map_inner_one measurable_subtype_coe.aemeasurable,
    ProbabilityTheory.charFun_map_eq_charFun_map_inner_one (μ := η) measurable_subtype_coe.aemeasurable]
  exact congrArg (fun μ : Measure ℝ ↦ charFun μ 1) (hproj z)

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_HemisphereMoments
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovery of a sphere measure from even moments on hemispheres

On the negative hemisphere for a given projection, the squared projection determines
the projection by the negative square root. Its law is compactly supported, so
its moments determine its law. The scalar projections then determine the measure.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory Set
open scoped RealInnerProductSpace

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem negativeProjection_eq_of_even_moments
    (ξ η : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure ξ] [IsFiniteMeasure η] (z : E)
    (hmom : ∀ j : ℕ,
      (∫ x in {x : Metric.sphere (0 : E) 1 | ⟪(x : E), z⟫ ≤ 0}, ⟪(x : E), z⟫ ^ (2 * j) ∂ξ) =
      ∫ x in {x : Metric.sphere (0 : E) 1 | ⟪(x : E), z⟫ ≤ 0}, ⟪(x : E), z⟫ ^ (2 * j) ∂η) :
    (ξ.restrict {x : Metric.sphere (0 : E) 1 | ⟪(x : E), z⟫ ≤ 0}).map (fun x : Metric.sphere (0 : E) 1 ↦ ⟪(x : E), z⟫) =
    (η.restrict {x : Metric.sphere (0 : E) 1 | ⟪(x : E), z⟫ ≤ 0}).map (fun x : Metric.sphere (0 : E) 1 ↦ ⟪(x : E), z⟫) := by
  let p (x : Metric.sphere (0 : E) 1) := ⟪(x : E), z⟫
  let H := {x | p x ≤ 0}
  let q := fun x ↦ p x ^ 2
  have hp : Measurable p := by dsimp [p]; fun_prop
  have hH : MeasurableSet H := measurableSet_le hp measurable_const
  have hq : Measurable q := hp.pow_const 2
  have hbound (μ : Measure (Metric.sphere (0 : E) 1)) :
      ∀ᵐ s ∂μ.map q, s ∈ Icc 0 (‖z‖ ^ 2) := by
    apply (ae_map_iff hq.aemeasurable measurableSet_Icc).2
    refine ae_of_all _ fun x ↦ ⟨sq_nonneg _, ?_⟩
    have hpx : |p x| ≤ ‖z‖ := by simpa [p] using abs_real_inner_le_norm (x : E) z
    simpa only [q, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hpx 2
  have heq : (ξ.restrict H).map q = (η.restrict H).map q := by
    apply measure_eq_of_moments_of_mem_Icc (hbound _) (hbound _)
    intro j
    rw [integral_map hq.aemeasurable (by fun_prop), integral_map hq.aemeasurable (by fun_prop)]
    simpa only [q, p, H, ← pow_mul] using hmom j
  have hrecover (μ : Measure (Metric.sphere (0 : E) 1)) :
      ((μ.restrict H).map q).map (fun t : ℝ ↦ - Real.sqrt t) = (μ.restrict H).map p := by
    rw [Measure.map_map (by fun_prop) hq]
    refine Measure.map_congr ((ae_restrict_mem hH).mono fun x hx ↦ ?_)
    change -Real.sqrt (p x ^ 2) = p x
    rw [Real.sqrt_sq_eq_abs, abs_of_nonpos hx, neg_neg]
  exact (hrecover ξ).symm.trans ((congrArg (Measure.map (fun t : ℝ ↦ -Real.sqrt t)) heq).trans
    (hrecover η))

/-- Even projection moments on all closed hemispheres determine a finite measure
on the sphere. -/
theorem sphereMeasure_eq_of_hemisphere_even_moments [FiniteDimensional ℝ E]
    (ξ η : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure ξ] [IsFiniteMeasure η]
    (hmom : ∀ (z v : E) (j : ℕ),
      (∫ x in {x : Metric.sphere (0 : E) 1 | ⟪(x : E), v⟫ ≤ 0}, ⟪(x : E), z⟫ ^ (2 * j) ∂ξ) =
      ∫ x in {x : Metric.sphere (0 : E) 1 | ⟪(x : E), v⟫ ≤ 0}, ⟪(x : E), z⟫ ^ (2 * j) ∂η) :
    ξ = η := by
  apply sphereMeasure_eq_of_negative_projection
  intro z
  exact negativeProjection_eq_of_even_moments ξ η z (hmom z z)

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_TriangleDensity
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.SphericalPerceptronFreeEnergy.instIsProbabilityMeasureRadialSpaceCanonicalRadialMassOfNatReal _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Gaussian smoothing of the absolute projections in the triangle-density argument -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ContDiff

section

private theorem gaussianAbsProfile_hasDerivAt (a : ℝ) :
    HasDerivAt gaussianAbsProfile (1 - 2 * (gaussianReal 0 1).real (Iic (-a))) a := by
  let μ := gaussianReal 0 1
  let s := Iic (-a)
  let q := s.indicator (fun _ => (2 : ℝ))
  have hms : MeasurableSet s := measurableSet_Iic
  have hq : Integrable q μ := (integrable_const (2 : ℝ)).indicator hms
  have hqint : ∫ x, (1 - q x) ∂μ = 1 - 2 * μ.real s := by
    rw [integral_sub (integrable_const _) hq, integral_indicator hms]
    simp [mul_comm]
  rw [← hqint]
  apply (hasDerivAt_integral_of_dominated_loc_of_lip (μ := μ) (F := fun t x : ℝ => |x + t|)
    (F' := fun x => 1 - q x) (bound := fun _ => (1 : ℝ)) (s := univ)
    univ_mem ?_ ?_ ?_ ?_ (integrable_const 1) ?_).2
  · exact Eventually.of_forall fun t => by fun_prop
  · exact (IsGaussian.integrable_id.add (integrable_const a)).abs
  · exact (integrable_const (1 : ℝ) |>.sub hq).aestronglyMeasurable
  · refine ae_of_all _ fun x => LipschitzOnWith.of_dist_le_mul ?_
    intro t ht u hu
    simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub (x + t) (x + u)
  · let : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
    filter_upwards [μ.ae_ne (-a)] with x hx
    have H := (hasDerivAt_id a).const_add x
    rcases lt_or_gt_of_ne hx with hl | hl
    · have hmem : x ∈ s := hl.le
      norm_num [q, hmem]
      simpa [Function.comp_def] using
        (hasDerivAt_abs_neg (show x + a < 0 by linarith)).comp a H
    · have hmem : x ∉ s := not_le_of_gt hl
      norm_num [q, hmem]
      simpa [Function.comp_def] using
        (hasDerivAt_abs_pos (show 0 < x + a by linarith)).comp a H

private theorem stdGaussian_cdf_hasDerivAt (a : ℝ) :
    HasDerivAt (fun t => (gaussianReal 0 1).real (Iic t)) (gaussianPDFReal 0 1 a) a := by
  let p := gaussianPDFReal 0 1
  have hp : Continuous p := by unfold p gaussianPDFReal; fun_prop
  have hpint : Integrable p := integrable_gaussianPDFReal 0 1
  have heq : (fun t => (gaussianReal 0 1).real (Iic t)) =
      fun t => (∫ x in Iic 0, p x) + ∫ x in (0 : ℝ)..t, p x := by
    funext t
    rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg _ _ x),
      ← intervalIntegral.integral_Iic_sub_Iic hpint.integrableOn hpint.integrableOn]
    ring
  rw [heq]
  exact (intervalIntegral.integral_hasDerivAt_right (hp.intervalIntegrable _ _)
    hp.aestronglyMeasurable.stronglyMeasurableAtFilter hp.continuousAt).const_add _

/-- Differentiating the smoothed absolute value twice gives twice the standard Gaussian density. -/
theorem gaussianAbsProfile_hasDerivAt_deriv (a : ℝ) :
    HasDerivAt (deriv gaussianAbsProfile) (2 * gaussianPDFReal 0 1 a) a := by
  have hdf := funext fun t => (gaussianAbsProfile_hasDerivAt t).deriv
  rw [hdf]
  have h := (hasDerivAt_const a (1 : ℝ)).sub
    (((stdGaussian_cdf_hasDerivAt (-a)).comp a (hasDerivAt_id a).neg).const_mul 2)
  simpa [Function.comp_def, gaussianPDFReal] using! h

theorem gaussianAbsProfile_smooth : ContDiff ℝ ∞ gaussianAbsProfile := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun a => (gaussianAbsProfile_hasDerivAt a).differentiableAt, ?_⟩
  refine contDiff_infty_iff_deriv.mpr
    ⟨fun a => (gaussianAbsProfile_hasDerivAt_deriv a).differentiableAt, ?_⟩
  rw [funext fun a => (gaussianAbsProfile_hasDerivAt_deriv a).deriv]
  unfold gaussianPDFReal
  fun_prop

/-- All even derivatives at the origin detect a moment, including the constant moment. -/
theorem gaussianAbsProfile_even_deriv_ne_zero (j : ℕ) :
    iteratedDeriv (2 * j) gaussianAbsProfile 0 ≠ 0 := by
  cases j with
  | zero =>
    simp only [Nat.mul_zero, iteratedDeriv_zero, gaussianAbsProfile, add_zero]
    let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    apply ne_of_gt
    rw [integral_pos_iff_support_of_nonneg (fun x => abs_nonneg x) IsGaussian.integrable_id.abs]
    have hs : Function.support (fun x : ℝ => |x|) = ({0} : Set ℝ)ᶜ := by ext x; simp
    simp [hs, measure_compl]
  | succ k =>
    rw [show 2 * (k+1) = 2 * k + 1 + 1 by omega,
      iteratedDeriv_succ', iteratedDeriv_succ',
      funext fun a => (gaussianAbsProfile_hasDerivAt_deriv a).deriv]
    have hp : (fun a => 2 * gaussianPDFReal 0 1 a) =
        fun a : ℝ => (2 / Real.sqrt (2 * Real.pi)) * Real.exp (-(a^2 / 2)) := by
      funext a
      simp [gaussianPDFReal, div_eq_mul_inv, mul_assoc]
    rw [hp, iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate,
      Polynomial.deriv_gaussian_eq_hermite_mul_gaussian,
      ← Polynomial.coeff_zero_eq_aeval_zero']
    have hc := Polynomial.coeff_hermite_explicit k 0
    simp at hc
    rw [hc]
    simp [Nat.doubleFactorial_pos _ |>.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- Differentiation on compact parameter sets with an integrable signed weight.
The bound on the derivative comes from the continuous kernel on a compact rectangle. -/
private theorem integral_weightedKernel_hasDerivAt {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {w : X → ℝ} (hw : Integrable w μ) (K K' : ℝ × X → ℝ)
    (hK : Continuous K) (hK' : Continuous K')
    (hd : ∀ t x, HasDerivAt (fun s => K (s,x)) (K' (t,x)) t) (a : ℝ) :
    HasDerivAt (fun t => ∫ x, w x * K (t,x) ∂μ) (∫ x, w x * K' (a,x) ∂μ) a := by
  let s := Icc (a - 1) (a + 1)
  have hs : s ∈ 𝓝 a := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := a - 1) (b := a + 1)).prod (isCompact_univ (X := X))).bddAbove_image
    (f := fun p : ℝ × X => |K' p|) hK'.abs.continuousOn
  obtain ⟨N, hN⟩ := (isCompact_univ (X := X)).bddAbove_image
    (f := fun x : X => |K (a,x)|) (hK.comp (continuous_const.prodMk continuous_id)).abs.continuousOn
  have hm (t : ℝ) : AEStronglyMeasurable (fun x => w x * K (t,x)) μ :=
    hw.aestronglyMeasurable.mul (hK.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun t x => w x * K (t,x)) (F' := fun t x => w x * K' (t,x))
    (bound := fun x => |w x| * M) hs (.of_forall hm) ?_ ?_ ?_ (hw.abs.mul_const M) ?_).2
  · apply (hw.abs.mul_const N).mono' (hm a)
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hN ⟨x, mem_univ _, rfl⟩) (abs_nonneg _)
  · exact hw.aestronglyMeasurable.mul
      (hK'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · refine ae_of_all _ fun x t ht => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hM ⟨(t,x), ⟨ht, mem_univ _⟩, rfl⟩) (abs_nonneg _)
  · exact ae_of_all _ fun x t _ => (hd t x).const_mul (w x)

/-- The Gaussian averages used in the proof of triangle density determine every even
moment of a bounded continuous projection. An integrable real weight allows signed measures. -/
theorem even_moments_zero_of_gaussianAbsProfile {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {w : X → ℝ} (hw : Integrable w μ) {u : X → ℝ} (hu : Continuous u)
    (hann : ∀ t : ℝ, ∫ x, w x * gaussianAbsProfile (t * u x) ∂μ = 0) (j : ℕ) :
    ∫ x, w x * u x ^ (2 * j) ∂μ = 0 := by
  let K (n : ℕ) (p : ℝ × X) :=
    u p.2 ^ n * iteratedDeriv n gaussianAbsProfile (p.1 * u p.2)
  have hc (n : ℕ) : Continuous (K n) :=
    ((hu.comp continuous_snd).pow n).mul
      ((gaussianAbsProfile_smooth.continuous_iteratedDeriv n (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).comp
        (continuous_fst.mul (hu.comp continuous_snd)))
  have hz (n : ℕ) : ∀ t : ℝ, ∫ x, w x * K n (t,x) ∂μ = 0 := by
    induction n with
    | zero => simpa [K] using hann
    | succ n ih =>
      intro t
      have hd (a : ℝ) (x : X) : HasDerivAt (fun s => K n (s,x)) (K (n+1) (a,x)) a := by
        have hl := (gaussianAbsProfile_smooth.differentiable_iteratedDeriv n (by exact_mod_cast ENat.natCast_lt_top n)
          (a * u x)).hasDerivAt
        convert! ((hl.comp a ((hasDerivAt_id a).mul_const (u x))).const_mul (u x ^ n)) using 1
        all_goals try with_reducible_and_instances rfl
        simp [K, iteratedDeriv_succ, pow_succ]
        ring
      have H := integral_weightedKernel_hasDerivAt hw (K n) (K (n+1)) (hc n) (hc (n+1)) hd t
      rw [funext ih] at H
      simpa using H.deriv.symm
  have H := hz (2 * j) 0
  simp only [K, zero_mul, ← mul_assoc, integral_mul_const, mul_eq_zero] at H
  exact H.resolve_right (gaussianAbsProfile_even_deriv_ne_zero j)

open scoped RealInnerProductSpace

/-- A finite signed weight on unit vectors annihilating all absolute projections
also annihilates every even power of every linear projection. -/
theorem even_moments_zero_of_abs_projections {E X : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {w : X → ℝ} (hw : Integrable w μ) {u : X → E} (hu : Continuous u)
    (hunit : ∀ x, ‖u x‖ = 1) (hann : ∀ g : E, ∫ x, w x * |⟪u x, g⟫| ∂μ = 0)
    (z : E) (j : ℕ) : ∫ x, w x * ⟪u x, z⟫ ^ (2 * j) ∂μ = 0 := by
  apply even_moments_zero_of_gaussianAbsProfile hw (hu.inner continuous_const) _ j
  intro t
  let γ := stdGaussian E
  let F (x : X) (g : E) := w x * |⟪u x, g + t • z⟫|
  have hdist (x : X) : γ.map (innerSL ℝ (u x)) = gaussianReal 0 1 := by
    rw [IsGaussian.map_eq_gaussianReal]
    simp only [γ, integral_strongDual_stdGaussian, variance_dual_stdGaussian,
      innerSL_apply_norm, hunit, one_pow, Real.toNNReal_one]
  have hinner (x : X) : w x * gaussianAbsProfile (t * ⟪u x, z⟫) = ∫ g, F x g ∂γ := by
    unfold F gaussianAbsProfile
    rw [← hdist x, integral_map (by fun_prop) (by fun_prop), integral_const_mul]
    simp [inner_add_right, real_inner_smul_right, innerSL_apply_apply ℝ]
  simp_rw [hinner]
  have hFi : Integrable (Function.uncurry F) (μ.prod γ) := by
    refine (hw.abs.mul_prod ((IsGaussian.integrable_id (μ := γ)).norm.add
      (integrable_const ‖t • z‖))).mono' ?_ ?_
    · apply hw.aestronglyMeasurable.comp_fst.mul
      exact ((hu.comp continuous_fst).inner
        (continuous_snd.add continuous_const) (𝕜 := ℝ)).abs.aestronglyMeasurable
    · refine ae_of_all _ fun p => ?_
      change ‖w p.1 * |⟪u p.1, p.2 + t • z⟫|‖ ≤ |w p.1| * (‖p.2‖ + ‖t • z‖)
      rw [Real.norm_eq_abs, abs_mul, abs_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      calc
        _ ≤ ‖u p.1‖ * ‖p.2 + t • z‖ := abs_real_inner_le_norm _ _
        _ = ‖p.2 + t • z‖ := by rw [hunit, one_mul]
        _ ≤ _ := norm_add_le _ _
  rw [integral_integral_swap hFi]
  simp only [F, hann, integral_zero]

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_TriangleMeasure
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2 _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Hemisphere projections determined by triangle supports -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace
section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
local notation "Sph" => Metric.sphere (0 : E) 1

private theorem integrable_sphere {ρ : Measure Sph} [IsFiniteMeasure ρ]
    {f : Sph → ℝ} (hf : Continuous f) : Integrable f ρ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem hemisphere_hinge_limit (ρ : Measure Sph) [IsFiniteMeasure ρ] (v w : E) :
    Tendsto (fun a : ℝ => ∫ x : Sph, max (max 0 (a * ⟪(x:E), v⟫)) ⟪(x:E), w⟫ -
      max 0 (a * ⟪(x:E), v⟫) ∂ρ) atTop
      (𝓝 (∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, max 0 ⟪(x:E), w⟫ ∂ρ)) := by
  let H := {x : Sph | ⟪(x:E), v⟫ ≤ 0}
  have hH : MeasurableSet H := measurableSet_le (by fun_prop) measurable_const
  rw [← integral_indicator hH]
  apply tendsto_integral_filter_of_dominated_convergence (fun x : Sph => |⟪(x:E), w⟫|)
  · exact .of_forall fun a => by fun_prop
  · refine .of_forall fun a => ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (le_max_left _ _))]
    calc
      _ ≤ max 0 ⟪(x:E), w⟫ := by grind
      _ ≤ _ := max_le (abs_nonneg _) (le_abs_self _)
  · exact integrable_sphere (by fun_prop)
  · refine ae_of_all _ fun x => ?_
    by_cases hx : ⟪(x:E), v⟫ ≤ 0
    · rw [indicator_of_mem (show x ∈ H from hx)]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (0:ℝ)] with a ha
      simp [max_eq_left (mul_nonpos_of_nonneg_of_nonpos ha hx)]
    · rw [indicator_of_notMem (show x ∉ H from hx)]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (⟪(x:E), w⟫ / ⟪(x:E), v⟫)] with a ha
      have hle := (div_le_iff₀ (lt_of_not_ge hx)).mp ha
      simp [max_eq_left (hle.trans (le_max_right 0 _))]

private theorem abs_projection_hemisphere_eq {μ ν : Measure Sph}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ v w : E, (∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂μ) =
      ∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂ν)
    (v w : E) : (∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, |⟪(x:E), w⟫| ∂μ) =
      ∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, |⟪(x:E), w⟫| ∂ν := by
  have hinge (b : E) : (∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, max 0 ⟪(x:E), b⟫ ∂μ) =
      ∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, max 0 ⟪(x:E), b⟫ ∂ν := by
    refine tendsto_nhds_unique (hemisphere_hinge_limit μ v b)
      ((hemisphere_hinge_limit ν v b).congr fun a => ?_)
    rw [integral_sub (integrable_sphere (by fun_prop)) (integrable_sphere (by fun_prop)),
      integral_sub (integrable_sphere (by fun_prop)) (integrable_sphere (by fun_prop))]
    have h0 := h (a • v) 0
    simp only [inner_zero_right, max_eq_left (le_max_left _ _), real_inner_smul_right] at h0
    simpa only [real_inner_smul_right, h0] using congrArg
      (· - ∫ x : Sph, max 0 (a * ⟪(x:E), v⟫) ∂ν) (h (a • v) b).symm
  have ha (x : Sph) : |⟪(x:E), w⟫| = max 0 ⟪(x:E), w⟫ + max 0 ⟪(x:E), -w⟫ := by
    rw [inner_neg_right]
    rcases le_total 0 ⟪(x:E), w⟫ with h | h <;> simp [h, neg_nonpos.mpr, neg_nonneg.mpr, abs_of_nonpos, abs_of_nonneg]
  simp_rw [ha]
  rw [integral_add (integrable_sphere (by fun_prop)) (integrable_sphere (by fun_prop)),
      integral_add (integrable_sphere (by fun_prop)) (integrable_sphere (by fun_prop)), hinge, hinge]

/-- Finite triangle integrals determine every even moment of the projections of
each closed hemisphere restriction. -/
theorem hemisphere_moments_eq_of_triangle_integrals {μ ν : Measure Sph}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ v w : E, (∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂μ) =
      ∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂ν)
    (z v : E) (j : ℕ) :
    (∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, ⟪(x:E), z⟫ ^ (2*j) ∂μ) =
    ∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, ⟪(x:E), z⟫ ^ (2*j) ∂ν := by
  let H := {x : Sph | ⟪(x:E), v⟫ ≤ 0}
  let α := μ.restrict H
  let β := ν.restrict H
  let ρ := α + β
  let : IsFiniteMeasure α := inferInstanceAs (IsFiniteMeasure (μ.restrict H))
  let : IsFiniteMeasure β := inferInstanceAs (IsFiniteMeasure (ν.restrict H))
  let : IsFiniteMeasure ρ := inferInstanceAs (IsFiniteMeasure (α + β))
  let : α.HaveLebesgueDecomposition ρ := Measure.haveLebesgueDecomposition_of_sigmaFinite α ρ
  let : β.HaveLebesgueDecomposition ρ := Measure.haveLebesgueDecomposition_of_sigmaFinite β ρ
  let w (x : Sph) := (α.rnDeriv ρ x).toReal - (β.rnDeriv ρ x).toReal
  have hα : α ≪ ρ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hβ : β ≪ ρ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hw : Integrable w ρ := by
    have ha := (integrable_toReal_rnDeriv_mul_iff hα).mpr (integrable_const (1:ℝ))
    have hb := (integrable_toReal_rnDeriv_mul_iff hβ).mpr (integrable_const (1:ℝ))
    simpa [w, Pi.sub_def] using ha.sub hb
  have hd {f : Sph → ℝ} (hf : Continuous f) :
      (∫ x, w x * f x ∂ρ) = (∫ x, f x ∂α) - ∫ x, f x ∂β := by
    simp only [w, sub_mul]
    rw [integral_sub ((integrable_toReal_rnDeriv_mul_iff hα).mpr (integrable_sphere hf))
      ((integrable_toReal_rnDeriv_mul_iff hβ).mpr (integrable_sphere hf)),
      integral_toReal_rnDeriv_mul hα, integral_toReal_rnDeriv_mul hβ]
  have he := even_moments_zero_of_abs_projections (u := fun x : Sph => (x:E)) hw
    continuous_subtype_val (fun x => by simp) (fun g => ?_) z j
  · rw [hd (by fun_prop)] at he
    exact sub_eq_zero.mp he
  · rw [hd (by fun_prop)]
    exact sub_eq_zero.mpr (abs_projection_hemisphere_eq h v g)

theorem eq_of_triangle_integrals (μ ν : Measure Sph)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ v w : E, (∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂μ) =
      ∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂ν) : μ = ν :=
  sphereMeasure_eq_of_hemisphere_even_moments μ ν (hemisphere_moments_eq_of_triangle_integrals h)

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_TriangleSpan
attribute [-instance] _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform density from separation of finite Borel measures -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set MeasureTheory
open scoped CompactlySupported

section

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

private theorem exists_measure_of_positiveLinearMap (P : C(X, ℝ) →ₚ[ℝ] ℝ) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ ∀ f : C(X, ℝ), ∫ x, f x ∂μ = P f := by
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f ↦ P f.toContinuousMap
      map_add' := fun f g ↦ P.map_add _ _
      map_smul' := fun c f ↦ P.map_smul _ _
      monotone' := fun _ _ h ↦ P.monotone h }
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, fun f ↦ ?_⟩
  let fc : C_c(X, ℝ) := ⟨f, HasCompactSupport.of_compactSpace _⟩
  exact RealRMK.integral_rieszMeasure Λ fc

/-- A family which determines finite Borel measures on a compact Hausdorff
space spans a uniformly dense subspace of the real continuous functions. -/
theorem dense_span_of_separates_measures (S : Set C(X, ℝ))
    (hsep : ∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      (∀ f ∈ S, ∫ x, f x ∂μ = ∫ x, f x ∂ν) → μ = ν) :
    Dense (Submodule.span ℝ S : Set C(X, ℝ)) := by
  intro f
  by_contra hf
  let M := (Submodule.span ℝ S).topologicalClosure
  have hf' : f ∉ M := hf
  obtain ⟨L, c, hM, hfc⟩ := geometric_hahn_banach_closed_point M.convex
    (Submodule.isClosed_topologicalClosure _) hf'
  have hzero (g : C(X, ℝ)) (hg : g ∈ M) : L g = 0 := by
    by_contra h
    have hc := hM ((c / L g) • g) (M.smul_mem _ hg)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h] at hc
    exact hc.false
  obtain ⟨P, N, hL⟩ := exists_positiveLinearMap_sub L
  obtain ⟨μ, hμ, hP⟩ := exists_measure_of_positiveLinearMap P
  obtain ⟨ν, hν, hN⟩ := exists_measure_of_positiveLinearMap N
  have heq := hsep μ ν fun g hg ↦ by
    rw [hP, hN]
    exact sub_eq_zero.mp ((hL g).symm.trans
      (hzero g ((Submodule.span ℝ S).le_topologicalClosure (Submodule.subset_span hg))))
  have hLf : L f = 0 := by rw [hL, ← hP, ← hN, heq, sub_self]
  have h0 := hM 0 M.zero_mem
  simp only [map_zero] at h0
  exact (h0.trans hfc).ne' hLf

section

open scoped RealInnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Triangle support functions, including degenerate triangles, span a uniformly
dense subspace of the continuous functions on the unit sphere. -/
theorem dense_span_triangleSupports :
    Dense (Submodule.span ℝ (triangleSupports E) : Set C(Metric.sphere (0 : E) 1, ℝ)) := by
  apply dense_span_of_separates_measures
  intro μ ν _ _ h
  apply eq_of_triangle_integrals μ ν
  intro v w
  have htri := h _ ⟨0, v, w, rfl⟩
  simpa only [sphereSupport, ContinuousMap.coe_mk, support,
    Finset.sup'_insert (Finset.insert_nonempty _ _), Finset.sup'_insert (Finset.singleton_nonempty _),
    Finset.sup'_singleton, inner_zero_right, max_assoc] using htri

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_MinkowskiDensity
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From triangle support density to the homogeneous flat diagonal law

Subtracting Gaussian mean width from the price leaves a function unchanged by
addition of triangles. Every linear combination of triangle support functions is
the difference of support functions of two finite Minkowski sums of triangles.
The Lipschitz bound in the support norm then determines the price on every
polytope.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Metric MeasureTheory ProbabilityTheory Filter
open scoped Pointwise Classical Topology

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
private theorem invariantUnder_zero (D : (S : Finset E) → S.Nonempty → ℝ) :
    InvariantUnder D {0} (Finset.singleton_nonempty _) := by
  intro S hS
  simp [show ({0} : Finset E) = 0 from rfl]

omit [InnerProductSpace ℝ E] in
private theorem invariantUnder_add {D : (S : Finset E) → S.Nonempty → ℝ}
    {P Q : Finset E} {hP : P.Nonempty} {hQ : Q.Nonempty}
    (hp : InvariantUnder D P hP) (hq : InvariantUnder D Q hQ) :
    InvariantUnder D (P + Q) (hP.add hQ) := by
  intro S hS
  simpa only [add_assoc] using (hq (S + P) (hS.add hP)).trans (hp S hS)

private theorem span_difference_of_triangles (D : (S : Finset E) → S.Nonempty → ℝ)
    (htri : ∀ a b c : E, InvariantUnder D {a, b, c} (Finset.insert_nonempty _ _))
    {f : C(sphere (0 : E) 1, ℝ)} (hf : f ∈ Submodule.span ℝ (triangleSupports E)) :
    ∃ (P M : Finset E) (hP : P.Nonempty) (hM : M.Nonempty),
      InvariantUnder D P hP ∧ InvariantUnder D M hM ∧
        f = sphereSupport P hP - sphereSupport M hM := by
  induction hf using Submodule.closure_induction with
  | zero =>
    refine ⟨{0}, {0}, _, _, invariantUnder_zero D, invariantUnder_zero D, ?_⟩
    simp
  | add x y _ _ hx hy =>
    obtain ⟨P, M, hP, hM, p, m, rfl⟩ := hx
    obtain ⟨Q, N, hQ, hN, q, n, rfl⟩ := hy
    refine ⟨P + Q, M + N, hP.add hQ, hM.add hN, invariantUnder_add p q, invariantUnder_add m n, ?_⟩
    rw [sphereSupport_add P Q hP hQ, sphereSupport_add M N hM hN]
    abel
  | smul_mem r g hg =>
    obtain ⟨a, b, c, rfl⟩ := hg
    let T : Finset E := {a, b, c}
    have hT : T.Nonempty := Finset.insert_nonempty _ _
    have scaled (s : ℝ) (hs : 0 ≤ s) :
        s • sphereSupport T hT =
          sphereSupport {s • a, s • b, s • c} (Finset.insert_nonempty _ _) := by
      ext u
      have h := support_smul T hT (u : E) hs
      change s * support T hT (u : E) = support {s • a, s • b, s • c} (Finset.insert_nonempty _ _) (u : E)
      simpa [T, Finset.image_insert] using h.symm
    by_cases hr : 0 ≤ r
    · refine ⟨{r • a, r • b, r • c}, {0}, _, _, htri _ _ _, invariantUnder_zero D, ?_⟩
      rw [sphereSupport_zero, sub_zero]
      exact scaled r hr
    · refine ⟨{0}, {-r • a, -r • b, -r • c}, _, _, invariantUnder_zero D, htri _ _ _, ?_⟩
      rw [sphereSupport_zero, zero_sub, ← scaled (-r) (by linarith)]
      simp [T]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Triangle additivity identifies a support-Lipschitz price on the homogeneous
flat once the continuous triangle supports have dense linear span. -/
theorem price_eq_meanWidth_of_dense_triangleSupports
    (hdense : Dense (Submodule.span ℝ (triangleSupports E) : Set C(sphere (0 : E) 1, ℝ)))
    (δ : Finset E → ℝ)
    (htriangle : ∀ a b c : E, δ {a, b, c} = (dist a b + dist b c + dist c a) / 2)
    (hadd : ∀ (S : Finset E), S.Nonempty → ∀ a b c : E,
      δ (S + {a, b, c}) = δ S + δ {a, b, c})
    (hL : ∃ C : ℝ, ∀ ε > 0, ∀ S T : Finset E, ∀ hS : S.Nonempty, ∀ hT : T.Nonempty,
      (∀ u ∈ sphere (0 : E) 1, |support S hS u - support T hT u| ≤ ε) →
        |δ S - δ T| ≤ C * ε)
    (S : Finset E) (hS : S.Nonempty) :
    δ S = meanWidth S hS := by
  let D (P : Finset E) (hP : P.Nonempty) := δ P - meanWidth P hP
  have tri (a b c : E) : InvariantUnder D {a, b, c} (Finset.insert_nonempty _ _) := by
    intro Q hQ
    simp only [D, hadd Q hQ, htriangle, meanWidth_add Q _ hQ (Finset.insert_nonempty _ _),
      meanWidth_triangle]
    ring
  have h0 : D {0} (Finset.singleton_nonempty _) = 0 := by
    have hp := htriangle (0 : E) 0 0
    have hw := meanWidth_triangle (0 : E) 0 0
    simp at hp hw
    simp [D, hp, hw]
  obtain ⟨C, hC⟩ := hL
  let A := Real.sqrt (2 * Real.pi) * ∫ u : E, ‖u‖ ∂stdGaussian E
  have hbound (ε : ℝ) (hε : 0 < ε) : |D S hS| ≤ (C + A) * ε := by
    obtain ⟨g, hg, hd⟩ := Metric.mem_closure_iff.mp (hdense (sphereSupport S hS)) ε hε
    obtain ⟨P, M, hP, hM, p, m, rfl⟩ := span_difference_of_triangles D tri hg
    have hclose (u : E) (hu : u ∈ sphere (0 : E) 1) :
        |support (S + M) (hS.add hM) u - support P hP u| ≤ ε := by
      let v : sphere (0 : E) 1 := ⟨u, hu⟩
      rw [dist_eq_norm] at hd
      have h := ((sphereSupport S hS - (sphereSupport P hP - sphereSupport M hM)).norm_coe_le_norm v).trans hd.le
      change |support S hS u - (support P hP u - support M hM u)| ≤ ε at h
      rw [support_add S M hS hM]
      convert h using 2
      all_goals try with_reducible_and_instances rfl
      ring
    have hp : D P hP = 0 := by
      have h := (p {0} (Finset.singleton_nonempty _)).trans h0
      simpa only [show ({0} : Finset E) = 0 from rfl, zero_add] using h
    have hm := m S hS
    have hpclose := hC ε hε (S + M) P (hS.add hM) hP hclose
    have hwclose := abs_meanWidth_sub_le (S + M) P (hS.add hM) hP hclose
    calc
      |D S hS| = |(δ (S + M) - δ P) -
          (meanWidth (S + M) (hS.add hM) - meanWidth P hP)| := by
        rw [← hm]
        unfold D at hp ⊢
        congr 1
        linarith
      _ ≤ _ := by
        rw [add_mul]
        exact (abs_sub _ _).trans (add_le_add hpclose hwclose)
  have hz : |D S hS| ≤ 0 := by
    apply ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun ε ↦ (C + A) * ε)
    · simpa using (tendsto_const_nhds (x := C + A)).mul
        (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    · exact Filter.Eventually.mono self_mem_nhdsWithin fun ε hε ↦ hbound ε hε
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hz)

/-- For a homogeneous price, wire normalization and the half-perimeter upper
bound suffice for the flat diagonal law. The three edge segments of a triangle
sum to its difference body, forcing the upper bound to be attained. -/
theorem homogeneousFlatLaw_of_triangle_le
    (δ : Finset E → ℝ) (hjoint : JointlyConvexPrice δ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsubmod : IntersectingSubmodular δ)
    (hscale : ∀ (S : Finset E), S.Nonempty → ∀ r : ℝ, 0 < r →
      δ (S.image (r • ·)) = r * δ S)
    (hpair : ∀ a b : E, δ {a, b} = dist a b)
    (hupper : ∀ a b c : E, δ {a, b, c} ≤ (dist a b + dist b c + dist c a) / 2)
    (S : Finset E) (hS : S.Nonempty) :
    δ S = meanWidth S hS := by
  have hsingle (x : E) : δ {x} = 0 := by simpa using hpair x x
  have hsum := price_add_le_of_jointConvex δ hjoint hscale
  have htrans := price_translate_of_add_le δ hsum hsingle
  have hseg := price_add_segment δ hmono htrans hsubmod hsum hpair
  have htriangle (a b c : E) : δ {a, b, c} = (dist a b + dist b c + dist c a) / 2 := by
    apply le_antisymm (hupper a b c)
    have hab : ({0, b - a} : Finset E).Nonempty := Finset.insert_nonempty _ _
    have hbc : ({0, c - b} : Finset E).Nonempty := Finset.insert_nonempty _ _
    have hbody : δ (({a, b, c} : Finset E) + {-a, -b, -c}) =
        dist a b + dist b c + dist c a := by
      rw [triangle_add_neg_eq_segments, hseg _ (hab.add hbc), hseg _ hab, hpair]
      simp [dist_eq_norm']
    have hbound := hsum {a, b, c} {-a, -b, -c} (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _)
    rw [hbody] at hbound
    have hneg := hupper (-a) (-b) (-c)
    simp only [dist_neg_neg] at hneg
    linarith
  exact price_eq_meanWidth_of_dense_triangleSupports dense_span_triangleSupports δ htriangle
    (price_add_triangle δ hsum hseg htriangle)
    (exists_price_lipschitz_of_jointConvex δ hjoint hmono hscale) S hS

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PatchContinuity
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Continuity of the price of moving sites

An extra site can inherit a binary common label from any occupied site for the
cost of a single wire. Summing these relocation costs gives continuity even
when sites collide or approach the boundary of a convex patch.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set
open scoped Classical Topology
section

variable {E ι : Type*} [PseudoMetricSpace E] {C : Set E}

private theorem patchPrice_sub_le (δ : Finset E → ℝ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsub : IntersectingSubmodular δ)
    (hpair : ∀ x ∈ C, ∀ y ∈ C, δ {x, y} = dist x y)
    (S : Finset ι) (hS : S.Nonempty) (x y : ι → E)
    (hx : ∀ i ∈ S, x i ∈ C) (hy : ∀ i ∈ S, y i ∈ C) :
    δ (S.image y) - δ (S.image x) ≤ ∑ i ∈ S, dist (x i) (y i) := by
  let B := S.image x
  have he : S.image y ⊆ B ∪ S.image y := Finset.subset_union_right
  have hupper := (hmono (hS.image _) he).trans
    (conditioning_union_image_le_of_nonempty hmono hsub (hS.image x) S y)
  refine (sub_le_iff_le_add'.mpr hupper).trans (Finset.sum_le_sum fun i hi => ?_)
  have hxi : {x i} ⊆ B := Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ hi)
  have hsingle : δ {x i} = 0 := by simpa using hpair _ (hx i hi) _ (hx i hi)
  have h := price_increment_le_of_subset δ hmono hsub (Finset.singleton_nonempty _) hxi (y i)
  simpa only [hpair _ (hy i hi) _ (hx i hi), hsingle, sub_zero, dist_comm (y i)] using h

/-- Transport bound for a list of sites moving within the patch, with repetitions allowed. -/
theorem patchPrice_dist_le (δ : Finset E → ℝ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsub : IntersectingSubmodular δ)
    (hpair : ∀ x ∈ C, ∀ y ∈ C, δ {x, y} = dist x y)
    (S : Finset ι) (hS : S.Nonempty) (x y : ι → E)
    (hx : ∀ i ∈ S, x i ∈ C) (hy : ∀ i ∈ S, y i ∈ C) :
    dist (δ (S.image x)) (δ (S.image y)) ≤ ∑ i ∈ S, dist (x i) (y i) := by
  rw [Real.dist_eq, abs_le]
  constructor
  · linarith [patchPrice_sub_le δ hmono hsub hpair S hS x y hx hy]
  · simpa only [dist_comm] using patchPrice_sub_le δ hmono hsub hpair S hS y x hy hx

/-- A finite configuration moving continuously in a patch has a continuous diagonal price. -/
theorem continuousOn_price_image {A : Type*} [TopologicalSpace A] {I : Set A}
    (δ : Finset E → ℝ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsub : IntersectingSubmodular δ)
    (hpair : ∀ x ∈ C, ∀ y ∈ C, δ {x, y} = dist x y)
    (S : Finset ι) (hS : S.Nonempty) (f : ι → A → E)
    (hC : ∀ i ∈ S, ∀ t ∈ I, f i t ∈ C) (hf : ∀ i ∈ S, ContinuousOn (f i) I) :
    ContinuousOn (fun t => δ (S.image fun i => f i t)) I := by
  intro t ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (g := fun s => ∑ i ∈ S, dist (f i s) (f i t))
    (.of_forall fun _ => dist_nonneg)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact patchPrice_dist_le δ hmono hsub hpair S hS (fun i => f i s) (fun i => f i t)
      (fun i hi => hC i hi s hs) (fun i hi => hC i hi t ht)
  · simpa using tendsto_finsetSum S (fun i hi => tendsto_iff_dist_tendsto_zero.mp (hf i hi t ht))

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PatchHull
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite convex hulls inside a patch

Keeping all occupied sites fixed and moving one extra index along a straight
segment yields the convexity of its price sublevel within the patch.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    {δ : Finset E → ℝ}

theorem JointlyConvexPriceOn.price_insert_of_mem_convexHull (hj : JointlyConvexPriceOn C δ)
    (hc : Convex ℝ C)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → (T : Set E) ⊆ C → δ S ≤ δ T)
    (S : Finset E) (hS : S.Nonempty) (hSC : (S : Set E) ⊆ C)
    {z : E} (hz : z ∈ convexHull ℝ (S : Set E)) : δ (insert z S) = δ S := by
  have hzC := convexHull_min hSC hc hz
  have hsub : (↑(insert z S) : Set E) ⊆ C := by
    rw [Finset.coe_insert]
    exact Set.insert_subset hzC hSC
  refine le_antisymm ?_ (hmono hS (Finset.subset_insert _ _) hsub)
  let L := {w : E | δ (insert w S) ≤ δ S}
  have hSL : (S : Set E) ⊆ C ∩ L := fun x hx ↦ ⟨hSC hx, by simp [L, Finset.insert_eq_of_mem hx]⟩
  suffices hCL : Convex ℝ (C ∩ L) from (convexHull_min hSL hCL hz).2
  intro x hx y hy a b ha hb hab
  refine ⟨hc hx.1 hy.1 ha hb hab, ?_⟩
  let P := S.image (fun s ↦ (s, s))
  have hin : ∀ p ∈ insert (x,y) P, p.1 ∈ C ∧ p.2 ∈ C := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨hx.1, hy.1⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨hSC hs, hSC hs⟩
  have h := hj (insert (x,y) P) (Finset.insert_nonempty _ _) hin a b ha hb hab
  have hid (s : E) : a • s + b • s = s := by rw [← add_smul, hab, one_smul]
  simp [P, Finset.image_image, Function.comp_def, hid] at h
  change δ (insert (a • x + b • y) S) ≤ δ S
  calc
    _ ≤ a * δ (insert x S) + b * δ (insert y S) := h
    _ ≤ a * δ S + b * δ S := add_le_add
      (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
    _ = _ := by rw [← add_mul, hab, one_mul]

theorem JointlyConvexPriceOn.price_union_of_subset_convexHull (hj : JointlyConvexPriceOn C δ)
    (hc : Convex ℝ C)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → (T : Set E) ⊆ C → δ S ≤ δ T)
    (S T : Finset E) (hS : S.Nonempty) (hSC : (S : Set E) ⊆ C)
    (hT : (T : Set E) ⊆ convexHull ℝ (S : Set E)) : δ (S ∪ T) = δ S := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert z T hz ih =>
    have hT' : (T : Set E) ⊆ convexHull ℝ (S : Set E) :=
      fun _ hy ↦ hT (Finset.mem_insert_of_mem hy)
    have hsub : (S : Set E) ⊆ ↑(S ∪ T) := Finset.subset_union_left
    have hUC : (↑(S ∪ T) : Set E) ⊆ C := by
      simpa only [Finset.coe_union] using Set.union_subset hSC (hT'.trans (convexHull_min hSC hc))
    rw [Finset.union_insert, hj.price_insert_of_mem_convexHull hc hmono _
      (hS.mono Finset.subset_union_left) hUC (convexHull_mono hsub (hT (Finset.mem_insert_self z T))),
      ih hT']

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_TangentProperties
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2 _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Structural properties of tangent diagonal prices

Blowing up a patch at an interior point preserves its finite price
inequalities and makes the limiting price homogeneous.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open Filter
open scoped Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    {δ D : Finset E → ℝ} {y : E}

theorem IsTangentPriceAt.monotone (ht : IsTangentPriceAt δ y D) (hy : y ∈ interior C)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → (T : Set E) ⊆ C → δ S ≤ δ T)
    ⦃S T : Finset E⦄ (hS : S.Nonempty) (hST : S ⊆ T) : D S ≤ D T := by
  apply le_of_tendsto_of_tendsto (ht S hS) (ht T (hS.mono hST))
  filter_upwards [self_mem_nhdsWithin, eventually_patch_image_subset hy T] with h (hh : 0 < h) hTC
  apply div_le_div_of_nonneg_right _ hh.le
  exact hmono (hS.image _) (Finset.image_subset_image hST) hTC

theorem IsTangentPriceAt.intersectingSubmodular (ht : IsTangentPriceAt δ y D)
    (hy : y ∈ interior C)
    (hsubmod : ∀ ⦃A B : Finset E⦄, (A : Set E) ⊆ C → (B : Set E) ⊆ C → (A ∩ B).Nonempty →
      δ (A ∪ B) + δ (A ∩ B) ≤ δ A + δ B) :
    IntersectingSubmodular D := by
  intro A B hI
  have hA := hI.mono Finset.inter_subset_left
  have hB := hI.mono Finset.inter_subset_right
  have hU := hA.mono (Finset.subset_union_left (s₂ := B))
  apply le_of_tendsto_of_tendsto ((ht _ hU).add (ht _ hI)) ((ht _ hA).add (ht _ hB))
  filter_upwards [self_mem_nhdsWithin, eventually_patch_image_subset hy A,
    eventually_patch_image_subset hy B] with h (hh : 0 < h) hAC hBC
  let g := fun x : E ↦ y + h • x
  have hinj : Function.Injective g := (add_right_injective y).comp (smul_right_injective E hh.ne')
  have heq := Finset.image_inter A B hinj
  have hsub := hsubmod hAC hBC (heq ▸ hI.image g)
  simp only [← add_div]
  apply div_le_div_of_nonneg_right _ hh.le
  change δ ((A ∪ B).image g) + δ ((A ∩ B).image g) ≤ _
  rw [Finset.image_union, heq]
  exact hsub

theorem IsTangentPriceAt.jointlyConvex (ht : IsTangentPriceAt δ y D)
    (hy : y ∈ interior C) (hj : JointlyConvexPriceOn C δ) : JointlyConvexPrice D := by
  intro P hP a b ha hb hab
  let M (p : E × E) := a • p.1 + b • p.2
  apply le_of_tendsto_of_tendsto (ht (P.image M) (hP.image _))
    (((ht (P.image Prod.fst) (hP.image _)).const_mul a).add
      ((ht (P.image Prod.snd) (hP.image _)).const_mul b))
  filter_upwards [self_mem_nhdsWithin, eventually_patch_image_subset hy (P.image Prod.fst),
    eventually_patch_image_subset hy (P.image Prod.snd)] with h (hh : 0 < h) h₁ h₂
  let g := fun x : E ↦ y + h • x
  let mapPair := fun p : E × E ↦ (g p.1, g p.2)
  have hin : ∀ p ∈ P.image mapPair, p.1 ∈ C ∧ p.2 ∈ C := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨h₁ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hq)),
      h₂ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hq))⟩
  have hineq := hj (P.image mapPair) (hP.image _) hin a b ha hb hab
  have hmap (p : E × E) : a • (g p.1) + b • (g p.2) = g (M p) := by
    dsimp [g, M]
    rw [smul_add, smul_add, smul_add, smul_comm a h, smul_comm b h]
    calc
      _ = (a • y + b • y) + (h • a • p.1 + h • b • p.2) := by abel
      _ = _ := by rw [← add_smul, hab, one_smul]
  simp only [Finset.image_image, Function.comp_def, mapPair, hmap] at hineq
  change δ ((P.image M).image g) / _ ≤ a * (δ ((P.image Prod.fst).image g) / _) +
    b * (δ ((P.image Prod.snd).image g) / _)
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ hh.le
  simpa only [Finset.image_image, Function.comp_def] using hineq

theorem IsTangentPriceAt.homogeneous (ht : IsTangentPriceAt δ y D)
    (S : Finset E) (hS : S.Nonempty) (t : ℝ) (htpos : 0 < t) :
    D (S.image (t • ·)) = t * D S := by
  have hlim := tangentPrice_rescale (f := fun h : ℝ ↦ δ (S.image fun x ↦ y + h • x))
    (ht S hS) htpos
  apply tendsto_nhds_unique (ht _ (hS.image _))
  simpa only [Finset.image_image, Function.comp_def, smul_smul, mul_comm t] using hlim

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_CenteredFlatLaw
attribute [-instance] _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Diagonal prices in a convex Euclidean patch

Rescale the finite price inequalities directly at an interior point. Their
limits have the homogeneous flat law, and the normal-cone estimates integrate
these local price identities along dilations of the configuration.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter Set
open scoped Topology Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {C : Set E} {δ : Finset E → ℝ}

/-- At every interior point the tangent price exists and is normalized mean width. -/
theorem DiagonalPriceLawsOn.hasTangentMeanWidth (H : DiagonalPriceLawsOn C δ) {y : E}
    (hy : y ∈ interior C) : HasTangentMeanWidth δ y := by
  obtain ⟨D, hD⟩ := exists_tangentPriceAt H.jointlyConvex hy (H.singleton (interior_subset hy))
    H.nonneg
  have hpair (a b : E) : D {a,b} = dist a b := by
    have hAB : ({a,b} : Finset E).Nonempty := Finset.insert_nonempty _ _
    apply tendsto_nhds_unique (hD _ hAB)
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin, eventually_patch_image_subset hy {a,b}]
      with h (hh : 0 < h) hsub
    have hmem (x : E) (hx : x ∈ ({a,b} : Finset E)) := hsub (Finset.mem_image_of_mem _ hx)
    simp only [Finset.image_insert, Finset.image_singleton, H.wire _ (hmem a (by simp)) _ (hmem b (by simp)),
      dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_of_pos hh]
    field_simp
  have htriangle (a b c : E) : D {a,b,c} ≤ (dist a b + dist b c + dist c a) / 2 := by
    have hABC : ({a,b,c} : Finset E).Nonempty := Finset.insert_nonempty _ _
    apply le_of_tendsto (hD _ hABC)
    filter_upwards [self_mem_nhdsWithin, eventually_patch_image_subset hy {a,b,c}]
      with h (hh : 0 < h) hsub
    have hmem (x : E) (hx : x ∈ ({a,b,c} : Finset E)) := hsub (Finset.mem_image_of_mem _ hx)
    have htri := H.triangle_le _ (hmem a (by simp)) _ (hmem b (by simp)) _ (hmem c (by simp))
    simp only [dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_of_pos hh] at htri
    simp only [Finset.image_insert, Finset.image_singleton, div_le_iff₀ hh]
    linarith only [htri]
  intro S hS
  have hflat := homogeneousFlatLaw_of_triangle_le D (hD.jointlyConvex hy H.jointlyConvex)
    (fun _ _ hne hst ↦ hD.monotone hy (fun _ _ _ h _ ↦ H.monotone h) hne hst)
    (hD.intersectingSubmodular hy (fun _ _ _ _ hab ↦ H.submodular hab)) hD.homogeneous hpair htriangle S hS
  rw [← hflat]
  exact hD S hS

/-- The flat diagonal law with the origin chosen in the relative interior and
adjoined to the finite set of sites. -/
theorem centeredFlatDiagonalLaw (H : DiagonalPriceLawsOn C δ) (hC : Convex ℝ C)
    (h0int : (0 : E) ∈ interior C) (S : Finset E) (hS0 : 0 ∈ S) (hSC : (S : Set E) ⊆ C) :
    δ S = meanWidth S ⟨0,hS0⟩ := by
  have hS : S.Nonempty := ⟨0, hS0⟩
  have hl (t : ℝ) (ht : t ∈ Icc 0 1) (x : E) (hx : x ∈ S) : t • x ∈ C := by
    simpa using hC (interior_subset h0int) (hSC hx)
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  apply flatDiagonalLaw_of_tangentMeanWidth δ H.monotone H.submodular hS0
    (H.singleton (interior_subset h0int))
  · intro t ht T hT
    refine H.jointlyConvex.price_union_of_subset_convexHull hC (fun _ _ _ h _ ↦ H.monotone h)
      _ T (hS.image _) ?_ hT
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    exact hl t (Ioo_subset_Icc_self ht) x hx
  · simpa using H.jointlyConvex.convexOn_dilation S hS 0 (convex_Icc (0 : ℝ) 1)
      (fun t ht x hx ↦ by simpa using hl t ht x hx)
  · exact continuousOn_price_image δ (fun _ _ _ h ↦ H.monotone h) H.submodular
      (fun _ hx _ hy ↦ H.pair hx hy) S hS (fun x t ↦ t • x)
      (fun x hx t ht ↦ hl t ht x hx) (by fun_prop)
  · intro t ht v hv
    apply H.hasTangentMeanWidth
    simpa using hC.combo_interior_self_mem_interior h0int (hSC hv)
      (sub_pos.mpr ht.2) ht.1 (sub_add_cancel 1 t)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PatchPullback
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Restricting finite prices to an affine subspace -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open scoped Classical

/-- Intersecting submodularity pulls back along an injection of sites. -/
theorem IntersectingSubmodular.pullback {E F : Type*} [DecidableEq E] [DecidableEq F]
    {δ : Finset F → ℝ} (h : IntersectingSubmodular δ) (f : E → F) (hf : Function.Injective f) :
    IntersectingSubmodular (fun S ↦ δ (S.image f)) := by
  intro A B hI
  simpa only [Finset.image_union, Finset.image_inter A B hf] using
    h (A := A.image f) (B := B.image f) (Finset.image_inter A B hf ▸ hI.image f)

/-- Monotonicity of prices is preserved under a relabeling or an identification of sites. -/
theorem monotone_price_image {E F : Type*} [DecidableEq F] {δ : Finset F → ℝ}
    (h : Monotone δ) (f : E → F) : Monotone (fun S : Finset E ↦ δ (S.image f)) :=
  fun _ _ hST ↦ h (Finset.image_subset_image hST)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Joint convexity pulls back by any affine map carrying the source patch into
the target patch. In particular this applies to an affine isometry onto the
affine span of a finite configuration. -/
theorem JointlyConvexPriceOn.pullback {C : Set E} {C' : Set F} {δ : Finset F → ℝ}
    (hj : JointlyConvexPriceOn C' δ) (f : E →ᵃ[ℝ] F) (hf : Set.MapsTo f C C') :
    JointlyConvexPriceOn C (fun S ↦ δ (S.image f)) := by
  intro P hP hPC a b ha hb hab
  let pair := fun p : E × E ↦ (f p.1, f p.2)
  have hmap : ∀ p ∈ P.image pair, p.1 ∈ C' ∧ p.2 ∈ C' := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨hf (hPC q hq).1, hf (hPC q hq).2⟩
  have h := hj (P.image pair) (hP.image _) hmap a b ha hb hab
  have hcomb (p : E × E) : f (a • p.1 + b • p.2) = a • f p.1 + b • f p.2 := by
    rw [show a = 1-b by linarith, ← AffineMap.lineMap_apply_module, ← AffineMap.lineMap_apply_module]
    exact f.apply_lineMap _ _ _
  simpa only [pair, Finset.image_image, Function.comp_def, hcomb] using h

/-- Restrict all the diagonal price laws along an affine isometric embedding. -/
theorem DiagonalPriceLawsOn.comp_affineIsometry {C : Set F} {δ : Finset F → ℝ}
    (H : DiagonalPriceLawsOn C δ) (f : E →ᵃⁱ[ℝ] F) :
    DiagonalPriceLawsOn (f ⁻¹' C) (fun S ↦ δ (S.image f)) where
  monotone := monotone_price_image H.monotone f
  submodular := H.submodular.pullback f f.injective
  jointlyConvex := H.jointlyConvex.pullback f.toAffineMap (fun _ hx ↦ hx)
  wire a ha b hb := by simpa using H.wire (f a) ha (f b) hb
  triangle_le := by
    intro a ha b hb c hc
    simpa using H.triangle_le (f a) ha (f b) hb (f c) hc

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_FlatLaw
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The flat diagonal law on an arbitrary convex Euclidean patch -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set
open scoped Classical RealInnerProductSpace
noncomputable section

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- On every convex Euclidean patch satisfying the diagonal price laws, the
price of a nonempty finite configuration equals its normalized Gaussian mean width. -/
theorem flatDiagonalLaw {C : Set E} {δ : Finset E → ℝ} (H : DiagonalPriceLawsOn C δ)
    (hC : Convex ℝ C) (S : Finset E) (hS : S.Nonempty) (hSC : (S : Set E) ⊆ C) :
    δ S = meanWidth S hS := by
  let K := convexHull ℝ (S : Set E)
  have hSK : (S : Set E) ⊆ K := subset_convexHull ℝ (S : Set E)
  have hKC : K ⊆ C := convexHull_min hSC hC
  obtain ⟨i, hrange, hint⟩ := exists_centered_affinePatch (convex_convexHull ℝ (S : Set E))
    (hS.to_set.mono hSK)
  let P := S.preimage i i.injective.injOn
  have himage : P.image i = S := by
    rw [Finset.image_preimage]
    exact Finset.filter_eq_self.mpr fun _ hx ↦ hrange (hSK hx)
  have h0K : (0 : (affineSpan ℝ K).direction) ∈ i ⁻¹' K := interior_subset hint
  have hup : (↑(insert 0 P) : Set (affineSpan ℝ K).direction) ⊆ i ⁻¹' C := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hKC h0K
    · exact hSC (Finset.mem_preimage.mp hx)
  have hh := centeredFlatDiagonalLaw (H.comp_affineIsometry i) (hC.affine_preimage i.toAffineMap)
    (interior_mono (Set.preimage_mono hKC) hint) (insert 0 P) (Finset.mem_insert_self _ _) hup
  have hi : (insert 0 P).image i = insert (i 0) S := by rw [Finset.image_insert, himage]
  have hprice := H.jointlyConvex.price_insert_of_mem_convexHull hC
    (fun _ _ _ h _ ↦ H.monotone h) S hS hSC h0K
  calc
    δ S = δ ((insert 0 P).image i) := by rw [hi, hprice]
    _ = meanWidth (insert 0 P) (Finset.insert_nonempty _ _) := hh
    _ = meanWidth ((insert 0 P).image i) ((Finset.insert_nonempty _ _).image _) :=
      (meanWidth_affineIsometry i _ (Finset.insert_nonempty _ _)).symm
    _ = meanWidth S hS := by
      have hmem : (({i 0} : Finset E) : Set E) ⊆ K := by
        simp only [Finset.coe_singleton, Set.singleton_subset_iff]
        exact h0K
      simpa only [hi, Finset.union_singleton] using meanWidth_union_of_subset_convexHull hS hmem

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_SpectralFlatLaw
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.HyperbolicObstruction.TangentRay.instPseudoMetricSpace _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.HyperbolicObstruction.CATZero.tangentDist_zero_left _root_.OAI.HyperbolicObstruction.CATZero.tangentDist_zero_right _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The flat diagonal law for spectral placement prices

Synchronized geodesic convexity is the geometric input. Monotonicity,
intersecting submodularity, and the triangle semiperimeter upper bound follow
from the evaluations of the concrete tensors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open HyperbolicObstruction Set
open scoped Classical

section

theorem IntersectingSubmodular.image_of_monotone {A B : Type*} {δ : Finset B → ℝ}
    (h : IntersectingSubmodular δ) (hmono : Monotone δ) (f : A → B) :
    IntersectingSubmodular (fun S : Finset A ↦ δ (S.image f)) := by
  intro S T hST
  have hsub := Finset.image_inter_subset f S T
  have hi := h (A := S.image f) (B := T.image f) ((hST.image f).mono hsub)
  dsimp only
  rw [Finset.image_union]
  exact (add_le_add_right (hmono hsub) _).trans hi

namespace SpectralPlacementPrices

open SiteTensor

variable {K : Type*} {X : Type} [Field K] [MetricSpace X] (P : SpectralPlacementPrices K X)
  (hX : CATZero X)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Euclidean convex combinations in the patch follow the unique geodesics.
The price of their binary diagonal is therefore jointly convex. -/
theorem jointlyConvexPriceOn_chart (hjoint : P.JointlyConvexDiagonal hX) {C : Set E}
    (hc : Convex ℝ C) {e : E → X} (he : ∀ x ∈ C, ∀ y ∈ C, dist (e x) (e y) = dist x y) :
    JointlyConvexPriceOn C (fun S ↦ P.diagonal (S.image e)) := by
  intro T hT hTC a b ha hb hab
  let : Nonempty T := hT.to_subtype
  have ht : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have hba : 1-b = a := by linarith
  have hcomb (p : T) : CATZero.segment hX (e p.val.1) (e p.val.2) b = e (a • p.val.1 + b • p.val.2) := by
    obtain ⟨hx,hy⟩ := hTC _ p.property
    rw [← hba, ← AffineMap.lineMap_apply_module]
    have hz := hc.lineMap_mem hx hy ht
    symm
    apply CATZero.eq_segment_of_dist hX ht
    · rw [he _ hx _ hz, he _ hx _ hy, dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg hb]
    · rw [he _ hz _ hy, he _ hx _ hy, dist_comm (AffineMap.lineMap _ _ _), dist_right_lineMap,
        Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
  have h := hjoint (I := T) (fun p ↦ e p.val.1) (fun p ↦ e p.val.2) b ht
  simp only [hcomb, P.price_binaryDiagonal_eq, hba] at h
  have him (f : E × E → E) :
      Finset.univ.image (fun p : T ↦ e (f p.val)) = (T.image f).image e := by
    ext x
    simp
  simpa only [him (fun p ↦ a • p.1 + b • p.2), him Prod.fst, him Prod.snd] using h

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The flat diagonal law for a genuine spectral price over any field, given
synchronized geodesic convexity of its placed binary diagonal. -/
theorem flatDiagonalLaw_chart (hjoint : P.JointlyConvexDiagonal hX)
    {C : Set E} (hc : Convex ℝ C) {e : E → X}
    (he : ∀ x ∈ C, ∀ y ∈ C, dist (e x) (e y) = dist x y)
    (S : Finset E) (hS : S.Nonempty) (hSC : (S : Set E) ⊆ C) :
    P.diagonal (S.image e) = meanWidth S hS := by
  apply flatDiagonalLaw (C := C) (δ := fun T ↦ P.diagonal (T.image e)) _ hc S hS hSC
  exact ⟨fun _ _ h ↦ P.diagonal_mono (Finset.image_subset_image h),
    P.intersectingSubmodular.image_of_monotone P.diagonal_mono e,
    P.jointlyConvexPriceOn_chart hX hjoint hc he,
    fun a ha b hb ↦ by simpa [he a ha b hb] using P.diagonal_pair (e a) (e b),
    fun a ha b hb c hc ↦ by
      simpa [he a ha b hb, he b hb c hc, he c hc a ha] using
        P.diagonal_triangle_le_half_perimeter (e a) (e b) (e c)⟩

end SpectralPlacementPrices

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_Book_BookTangentMarginal
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The contracted configurations in the tangent hull

The original points at fraction `hM` toward the corners and toward `x` have
bounded representatives in the rescaled ultralimit. The flat law on the
Euclidean hull computes the two limits of their diagonal prices, before and
after adjoining the point displaced by `he`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
namespace Book

open HyperbolicObstruction Filter Set
open scoped Topology RealInnerProductSpace Classical

private theorem image_univ_subtype {U V : Type*} (T : Finset U) (f : U → V) :
    (Finset.univ.image fun p : T ↦ f p.val) = T.image f := by
  ext v
  simp

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace (Lift E)]

/-- The contraction of the occupied center, all corners, and the opposite
point realizes the width increment in `eq:book-marginal`. The flat-law
hypothesis applies to finite configurations in isometrically embedded
Euclidean apex hulls of the limiting price. -/
theorem tendsto_contractedSites_widthIncrement (hX : CATZero X) (ω : Ultrafilter ℕ)
    (hω : (ω : Filter ℕ) ≤ atTop) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (h₀ : Tendsto s atTop (𝓝 0))
    {U : Set E} {φ : E → X} (hφ : ∀ u ∈ U, ∀ z ∈ U, dist (φ u) (φ z) = dist u z)
    {y g : E} (hy : U ∈ 𝓝 y) (x : X) (hg : HasGradientAt (fun u ↦ dist (φ u) x) g y)
    (C : Finset E) (hC : (C : Set E) ⊆ U) (e : E) {M : ℝ} (hM : 0 ≤ M)
    (δ : Finset X → ℝ) (hz : ∀ p, δ {p} = 0) (hmove : DiagonalTransport δ)
    (hflat : ∀ (a : E) (H : ℝ) (F : flatApexHull a H → Blowup ω hs (φ y)), Isometry F →
      ∀ (V : Finset (flatApexHull a H)) (hV : V.Nonempty),
      blowupDiagonal ω hs (φ y) δ (V.image F) = meanWidth (V.image Subtype.val) (hV.image _)) :
    let S := insert (liftedDirection g (dist (φ y) x)) (centeredCorners C y)
    Tendsto (fun n ↦
      let A := contractedSites (CATZero.segment hX) (φ y) (oldConfiguration φ x C y) (s n * M)
      (δ (insert (φ (y + s n • e)) A) - δ A) / s n) (ω : Filter ℕ)
      (𝓝 (widthIncrement S (Finset.insert_nonempty _ _) (horizontal e) M)) := by
  let Xy := liftedDirection g (dist (φ y) x)
  let A := M • Xy
  let B := flatApexHull A.fst A.snd
  let apex : B := ⟨A, flatApexHull_apex_mem _ _⟩
  let base (v : E) : B := ⟨horizontal v, flatApexHull_base_mem _ _ _⟩
  let ray := raySection (φ := φ) (y := y) ω hs hX x hM
  let page := pageSection ω hs hφ hy
  obtain ⟨F, hF, hbase, hapex⟩ := exists_tangentHull_isometry ω hs hφ hy hX x hM hω h₀ hg
  let Pair := BlowupSection ω hs (φ y) × B
  let horizontalPair (v : E) : Pair := (page v, base v)
  let rayPair : Pair := (ray, apex)
  let R : Finset Pair := insert rayPair (insert (horizontalPair 0)
    (C.image (fun z ↦ horizontalPair (M • (z - y)))))
  let S := insert Xy (centeredCorners C y)
  let raw (n : ℕ) (p : Pair) := (p.1.val n).val
  let coords (p : Pair) : Lift E := p.2.val
  have paired (p : Pair) (hp : p ∈ insert (horizontalPair e) R) : MetricLimit.point p.1 = F p.2 := by
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact (hbase e).symm
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hapex.symm
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact (hbase 0).symm
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hp
    exact (hbase _).symm
  have limit (T : Finset Pair) (hT : T.Nonempty) (hsub : T ⊆ insert (horizontalPair e) R) :
      Tendsto (fun n ↦ δ (T.image (raw n)) / s n) (ω : Filter ℕ)
        (𝓝 (meanWidth (T.image coords) (hT.image _))) := by
    let := hT.to_subtype
    let z (p : T) := p.val.1
    have hc := tendsto_blowupDiagonal ω hs (φ y) δ hz hmove.finite z
    have hl : (Finset.univ.image fun p : T ↦ MetricLimit.point (z p)) = (T.image Prod.snd).image F := by
      rw [Finset.image_image, ← image_univ_subtype T (F ∘ Prod.snd)]
      exact Finset.image_congr fun p _ ↦ paired p.val (hsub p.prop)
    rw [hl, hflat _ _ F hF _ (hT.image Prod.snd)] at hc
    have heval (n : ℕ) :
        Finset.univ.image (fun i ↦ ((z i).val n).val) = T.image (raw n) :=
      image_univ_subtype T (raw n)
    simpa only [heval, Finset.image_image, Function.comp_def, coords] using hc
  have hnR : R.Nonempty := Finset.insert_nonempty _ _
  let Cₙ (n : ℕ) := contractedSites (CATZero.segment hX) (φ y) (oldConfiguration φ x C y) (s n * M)
  have rawEq : ∀ᶠ n in atTop, R.image (raw n) = Cₙ n := by
    have hscale : Tendsto (fun n ↦ s n * M) atTop (𝓝 0) := by simpa using h₀.mul_const M
    filter_upwards [eventually_raySection (φ := φ) (y := y) ω hs hX x hM h₀,
      eventually_pageSection ω hs hφ hy h₀ (0 : E),
      (C.eventually_all).mpr (fun z hz ↦ eventually_pageSection_segment ω hs hφ hy hX
        hM h₀ (hC hz)), hscale.eventually_lt_const zero_lt_one] with n hr hc hz hn
    have hself : CATZero.segment hX (φ y) (φ y) (s n * M) = φ y :=
      dist_eq_zero.mp (by rw [dist_comm, CATZero.segment_left hX _ _
        ⟨mul_nonneg (hs n).le hM, hn.le⟩, dist_self, mul_zero])
    simp only [raw, R, Cₙ, contractedSites, oldConfiguration, Finset.image_insert,
      Finset.image_image, Function.comp_def, rayPair, horizontalPair, ray, page, hr, hc,
      smul_zero, add_zero, hself]
    rw [Finset.image_congr hz]
    simp [Finset.insert_comm]
  have Rcoords : R.image coords = S.image (M • ·) := by
    simp only [coords, R, S, Finset.image_insert, Finset.image_image, Function.comp_def,
      centeredCorners, horizontalPair, rayPair, base, apex, A, smul_zero]
    have hzero : horizontal (0 : E) = 0 := rfl
    have hsm (z : E) : horizontal (M • z) = M • horizontal z := by
      apply (WithLp.equiv 2 _).injective
      exact Prod.ext rfl (by simp [horizontal])
    simp only [hzero, hsm]
  have rc := limit R hnR (Finset.subset_insert (horizontalPair e) R)
  have re := limit (insert (horizontalPair e) R) (Finset.insert_nonempty _ _) (Finset.Subset.refl _)
  have he : (insert (horizontalPair e) R).image coords = insert (horizontal e) (S.image (M • ·)) := by
    rw [Finset.image_insert, Rcoords]
  simp only [he, Rcoords] at rc re
  have hwidth : meanWidth (insert (horizontal e) (S.image (M • ·))) (Finset.insert_nonempty _ _) -
      meanWidth (S.image (M • ·)) ((Finset.insert_nonempty _ _).image _) =
      widthIncrement S (Finset.insert_nonempty _ _) (horizontal e) M := by
    unfold widthIncrement
    congr!
  have hw := re.sub rc
  rw [hwidth] at hw
  apply hw.congr'
  filter_upwards [hω rawEq, hω (eventually_pageSection ω hs hφ hy h₀ e)] with n hr hpe
  simp only [Finset.image_insert, hr, raw, horizontalPair, page, hpe, Cₙ, sub_div]

/-- On an isometrically embedded Euclidean hull, the field's spectral diagonal
has its normalized width over every field. Geodesic convexity is inherited
from the original price before rescaling. -/
theorem blowupDiagonal_flatApexHull {X E K : Type} [Field K] [MetricSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace (Lift E)] [BorelSpace (Lift E)]
    (P : SpectralPlacementPrices K X) (hX : CATZero X) (hjoint : P.JointlyConvexDiagonal hX)
    (ω : Ultrafilter ℕ) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (o : X)
    (a : E) (H : ℝ) (F : flatApexHull a H → Blowup ω hs o) (hF : Isometry F)
    (V : Finset (flatApexHull a H)) (hV : V.Nonempty) :
    blowupDiagonal ω hs o P.diagonal (V.image F) = meanWidth (V.image Subtype.val) (hV.image _) := by
  let Q := blowupSpectralPrices ω hs o P
  let hB := blowup_catZero hX ω hs o
  have hQ : Q.JointlyConvexDiagonal hB := fun x y t ht ↦
    blowupSpectralPrices_jointConvex ω hs o P hX _ hjoint x y ht
  let C := flatApexHull a H
  let f (v : Lift E) := if h : v ∈ C then F ⟨v, h⟩ else F ⟨_, flatApexHull_apex_mem a H⟩
  have hf (v : C) : f v.val = F v := dite_eq_left v.prop
  have hd (v : Lift E) (hv : v ∈ C) (w : Lift E) (hw : w ∈ C) :
      dist (f v) (f w) = dist v w := by
    rw [hf ⟨v,hv⟩, hf ⟨w,hw⟩, hF.dist_eq]; rfl
  have hVC : (↑(V.image Subtype.val) : Set (Lift E)) ⊆ C := by
    rintro _ hp
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hp
    exact v.prop
  rw [blowupDiagonal_spectralPrices _ _ _ _ _ (hV.image F)]
  have h := Q.flatDiagonalLaw_chart hB hQ (convex_convexHull _ _) hd
    (V.image Subtype.val) (hV.image _) hVC
  simpa only [Finset.image_image, Function.comp_def, hf] using h

end Book

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_Book_BookOutward
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_aux _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_left _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_right
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The outward sphere comparison from the doubled cubes

The equalities on the corner diagonals give independence. The tangent
construction and the flat law on its Euclidean hull compute the contracted
price limits required for the opposite-page distance function.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
namespace Book

open HyperbolicObstruction Filter Set
open scoped Topology Classical

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
local notation "E" => EuclideanSpace ℝ ι

set_option maxHeartbeats 600000 in
/-- The outward comparison for an opposite point of a doubled chart.
The flat diagonal law is used on the two original cubes and on the isometric
Euclidean apex hulls at points of the second cube. -/
theorem facetOutwardComparison_of_doubled_cube_prices
    (δ : Finset X → ℝ) (hX : CATZero X) (b c : E → X) (i : ι) (v₀ : LiftSphere E)
    (hsub : IntersectingSubmodular δ)
    (hmono : ∀ ⦃S T⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hpair : ∀ u v : X, δ {u, v} = dist u v) (hmove : DiagonalTransport δ)
    (hc : ∀ u ∈ coordinateCube ι 2, ∀ v ∈ coordinateCube ι 2, dist (c u) (c v) = dist u v)
    (hbc : (coordinateCube ι 1).EqOn b c)
    (hflatb : ∀ (T : Finset E) (hT : T.Nonempty), (T : Set E) ⊆ coordinateCube ι 2 →
      δ (T.image b) = meanWidth T hT)
    (hflatc : ∀ (T : Finset E) (hT : T.Nonempty), (T : Set E) ⊆ coordinateCube ι 2 →
      δ (T.image c) = meanWidth T hT)
    (hboth : δ ((coordinateCubeCorners ι 2).image b ∪ (coordinateCubeCorners ι 2).image c) =
      3 * innerCubeWidth ι)
    (ω : Ultrafilter ℕ) (hω : (ω : Filter ℕ) ≤ atTop)
    (s : ℕ → ℝ) (hs : ∀ n, 0 < s n) (h₀ : Tendsto s atTop (𝓝 0))
    (hflatTangent : ∀ y ∈ interior (coordinateCube ι 2), 1 < y i →
      TangentHullWidth E X δ ω hs (c y))
    {z : E} (hz : z ∈ coordinateCube ι 2) :
    FacetOutwardComparison (widthSphereMeasure v₀) i (fun w => dist (c w) (b z)) := by
  have hs' : Tendsto s (ω : Filter ℕ) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h₀.mono_left hω, Eventually.of_forall hs⟩
  have hcorn : (coordinateCubeCorners ι 1 : Set E) ⊆ coordinateCube ι 2 := by
    refine Subset.trans ?_ (coordinateCube_one_subset_interior_two.trans interior_subset)
    rw [← convexHull_coordinateCubeCorners (ι := ι) (zero_le_one' ℝ)]
    exact subset_convexHull _ _
  apply facetOutwardComparison_of_contracted_prices δ (CATZero.segment hX) c (b z) i v₀ hsub
    hmono (price_insert_catZero_segment hX hsub hmono hpair) hflatc
    (δ (insert (b z) ((coordinateCubeCorners ι 1).image b)) - δ ((coordinateCubeCorners ι 1).image b))
    (fun _ hCT hT => opposite_tip_price_of_corner_prices hsub hmono b c hbc hflatb hflatc hboth hz hCT hT)
    s hs'
  intro y hy hyi _ hdiff M hM
  have hl := tendsto_contractedSites_widthIncrement hX ω hω hs h₀ hc
    (mem_interior_iff_mem_nhds.mp hy) (b z) hdiff.hasGradientAt
    (coordinateCubeCorners ι 1) hcorn (EuclideanSpace.single i (1 : ℝ)) hM.le δ
    (fun p => by simpa using hpair p p) hmove (hflatTangent y hy hyi)
  dsimp only at hl ⊢
  convert hl using 2
  all_goals try with_reducible_and_instances rfl
  congr!

end Book

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_SpectralBookOutward
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_aux _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_left _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_right
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Outward comparison for spectral placement prices

We specialize the two-cube calculation to actual prices in a field. The
geometric price input of Proposition `prop:plane` is joint convexity.
The flat law for the charts and the tangent hulls follows from it.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
section

open HyperbolicObstruction Filter Set Book
open scoped Topology Classical

variable {K X ι : Type} [Field K] [MetricSpace X] [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι

set_option maxHeartbeats 500000 in
/-- The outward comparison in the proof of the book theorem, for a spectral
space over any field. The outer corners have the price supplied by doubling. -/
theorem spectral_facetOutwardComparison
    (P : SpectralPlacementPrices K X) (hX : CATZero X) (hjoint : P.JointlyConvexDiagonal hX)
    (b c : E → X) (i : ι) (v₀ : LiftSphere E)
    (hb : ∀ u ∈ coordinateCube ι 2, ∀ v ∈ coordinateCube ι 2, dist (b u) (b v) = dist u v)
    (hc : ∀ u ∈ coordinateCube ι 2, ∀ v ∈ coordinateCube ι 2, dist (c u) (c v) = dist u v)
    (hbc : (coordinateCube ι 1).EqOn b c)
    (hboth : P.diagonal ((coordinateCubeCorners ι 2).image b ∪ (coordinateCubeCorners ι 2).image c) =
      3 * innerCubeWidth ι)
    (ω : Ultrafilter ℕ) (hω : (ω : Filter ℕ) ≤ atTop)
    (s : ℕ → ℝ) (hs : ∀ n, 0 < s n) (h₀ : Tendsto s atTop (𝓝 0))
    {z : E} (hz : z ∈ coordinateCube ι 2) :
    FacetOutwardComparison (widthSphereMeasure v₀) i (fun w => dist (c w) (b z)) := by
  let C := coordinateCube ι 2
  have hC : Convex ℝ C := convex_coordinateCube (by norm_num)
  have flat (e : E → X) (he : ∀ u ∈ C, ∀ v ∈ C, dist (e u) (e v) = dist u v) :
      ∀ (T : Finset E) (hT : T.Nonempty), (T : Set E) ⊆ C →
        P.diagonal (T.image e) = meanWidth T hT := by
    exact P.flatDiagonalLaw_chart hX hjoint hC he
  apply facetOutwardComparison_of_doubled_cube_prices P.diagonal hX b c i v₀ P.intersectingSubmodular
    (fun _ _ _ h => P.diagonal_mono h) P.diagonal_pair (fun _ => P.diagonal_transport)
    hc hbc (flat b hb) (flat c hc) hboth ω hω s hs h₀ _ hz
  intro y _ _ a H F hF T hT
  exact blowupDiagonal_flatApexHull P hX hjoint ω hs (c y) a H F hF T hT

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_SpectralBookConstruction
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_aux _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_left _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_right
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Opening the third page from doubled spectral cubes

The corner price supplied by doubling gives the outward comparison at every
exterior differentiability point. The distance formula identifies the bounded
slabs, and integer magnifications give spectral prices on the entire book.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
section

open Filter Set MeasureTheory HyperbolicObstruction Book
open scoped Topology Classical

variable {K X ι : Type} [Field K] [MetricSpace X] [Fintype ι] [DecidableEq ι]

variable (P : SpectralPlacementPrices K X) (hX : CATZero X) (hjoint : P.JointlyConvexDiagonal hX)
    (b c : (EuclideanSpace ℝ (Option ι)) → X)
    (hb : ∀ u ∈ coordinateCube (Option ι) 2, ∀ v ∈ coordinateCube (Option ι) 2,
      dist (b u) (b v) = dist u v)
    (hc : ∀ u ∈ coordinateCube (Option ι) 2, ∀ v ∈ coordinateCube (Option ι) 2,
      dist (c u) (c v) = dist u v)
    (hbc : (coordinateCube (Option ι) 1).EqOn b c)
    (hboth : P.diagonal ((coordinateCubeCorners (Option ι) 2).image b ∪
      (coordinateCubeCorners (Option ι) 2).image c) = 3 * innerCubeWidth (Option ι))

include P hX hjoint b c hb hc hbc hboth

set_option maxHeartbeats 400000 in
/-- From the two doubled charts with their combined corner price, obtain
spectral prices over the same field on the full three-page book. -/
theorem exists_book_prices_of_doubled_cubes_q682_oai :
    Nonempty (SpectralPlacementPrices K (Book (EuclideanSpace ℝ ι))) := by
  let e : (EuclideanSpace ℝ (Option ι)) := EuclideanSpace.single none 1
  let v₀ : LiftSphere (EuclideanSpace ℝ (Option ι)) := ⟨horizontal e, mem_sphere_zero_iff_norm.mpr (by simp [e, horizontal])⟩
  let ω : Ultrafilter ℕ := Ultrafilter.of atTop
  let s (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hs (n : ℕ) : 0 < s n := by dsimp [s] <;> positivity
  have hcmp (p : (EuclideanSpace ℝ (Option ι))) (hp : p ∈ upperUnitCubeFacet none)
      (_ : ∀ j, j ≠ none → p j ∈ Ioo (-1 : ℝ) 1) (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) :
      FacetOutwardComparison (widthSphereMeasure v₀) none (fun w => dist (c w) (b (p + r • e))) := by
    exact spectral_facetOutwardComparison (ι := Option ι) (z := p + r • e)
      P hX hjoint b c none v₀ hb hc hbc hboth ω
      (Ultrafilter.of_le atTop) s hs tendsto_one_div_add_atTop_nhds_zero_nat
      (outward_tip_mem_coordinateCube_two hp ⟨hr.1.le, hr.2⟩)
  obtain ⟨f, hf⟩ := exists_boundedBook_of_outward_comparison (widthSphereMeasure v₀)
    (isCAT0_of_catZero hX) hb hc hbc hcmp
  exact ⟨P.bookOfIsometry f hf⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

theorem solution : type_of% @OAI.LinearAlgebra.SpectralBooks.exists_book_prices_of_doubled_cubes_q682_oai := @OAI.LinearAlgebra.SpectralBooks.exists_book_prices_of_doubled_cubes_q682_oai
