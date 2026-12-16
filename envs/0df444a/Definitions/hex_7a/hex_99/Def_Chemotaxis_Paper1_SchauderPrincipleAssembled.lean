-- Prove2me | Definitions.hex_7a.hex_99.Def_Chemotaxis_Paper1_SchauderPrincipleAssembled
-- name    : Chemotaxis_Paper1_SchauderPrincipleAssembled
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:41:52.888004+00:00
-- url     : https://prove2.me/theorems/7a99e1fb-1fbe-5499-944e-8f787ee939cd
-- title:
--   Finite-cube and compact-open fixed-point principles
-- statement:
--   For every $n\in\mathbb N$, a map continuous on $[0,1]^n$ and carrying that cube into itself has a fixed point there. Finite-dimensional cube self-maps with local reconstruction estimates yield a sequence $(U_N)$ in the profile set $A$ with residuals tending to zero uniformly on each compact interval. The projected form uses maps $P_N\circ T\circ L_N$, with $P_N$ the projection and $L_N$ the lift.
--   $$
--   \forall R>0,\qquad \lim_{N\to\infty}\sup_{|x|\le R}|T(U_N)(x)-U_N(x)|=0.
--   $$
--   With the projected approximation data, continuity on $A$ for local uniform convergence and sequential compactness of the image for local uniform convergence give a profile $U\in A$ with $T(U)=U$.
--
--   These auxiliary results connect finite-dimensional fixed points to approximate profile fixed points and then to an exact fixed point on the whole line under the stated continuity and compactness conditions.
-- source:
--   Chemotaxis/Paper1/SchauderPrincipleAssembled.lean, lines 14-132, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c1.hex_a4.Def_Chemotaxis_Paper1_TravelingWaveEstimatesBase
import Definitions.hex_0d.hex_b6.Def_Chemotaxis_Paper1_WaveLocalUniformCubeApproximation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper1
open Set Finset Filter Topology
open Chemotaxis.Paper1.Freudenthal
noncomputable section
namespace Freudenthal
/-- Exact fixed point on the finite cube, obtained from the committed finite-cube
Brouwer approximate theorem by compactness and continuity. -/
theorem brouwer_fixedPoint_unitCube {n : ℕ}
    {T : (Fin n → ℝ) → Fin n → ℝ}
    (hT : Set.MapsTo T (unitCube n) (unitCube n))
    (hTcont : ContinuousOn T (unitCube n)) :
    ∃ x ∈ unitCube n, T x = x := by
  classical
  let eps : ℕ → ℝ := fun m => (1 : ℝ) / (m + 1)
  have heps_pos : ∀ m, 0 < eps m := by
    intro m
    dsimp [eps]
    positivity
  let xseq : ℕ → Fin n → ℝ := fun m =>
    Classical.choose (brouwer_cube_approx hT hTcont (eps m) (heps_pos m))
  have hxseq_mem : ∀ m, xseq m ∈ unitCube n := by
    intro m
    exact (Classical.choose_spec
      (brouwer_cube_approx hT hTcont (eps m) (heps_pos m))).1
  have hxseq_close : ∀ m, ‖T (xseq m) - xseq m‖ ≤ eps m := by
    intro m
    exact (Classical.choose_spec
      (brouwer_cube_approx hT hTcont (eps m) (heps_pos m))).2
  obtain ⟨x, hx, φ, hφ, htend⟩ :=
    (isCompact_unitCube n).tendsto_subseq hxseq_mem
  refine ⟨x, hx, ?_⟩
  have htend' : Tendsto (fun j => xseq (φ j)) atTop (𝓝 x) := by
    simpa [Function.comp_def] using htend
  have hTtend : Tendsto (fun j => T (xseq (φ j))) atTop (𝓝 (T x)) := by
    apply (hTcont.continuousWithinAt hx).tendsto.comp
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      htend' (Eventually.of_forall (fun j => hxseq_mem (φ j)))
  have hdiff_tend :
      Tendsto (fun j => T (xseq (φ j)) - xseq (φ j)) atTop (𝓝 (T x - x)) :=
    hTtend.sub htend'
  have hgap0 : Tendsto (fun j => eps (φ j)) atTop (𝓝 0) := by
    have hmono : Tendsto (fun j => ((φ j : ℝ) + 1)) atTop atTop := by
      apply tendsto_atTop_add_const_right
      exact tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
    simpa [eps, Nat.cast_add, Nat.cast_one] using
      hmono.inv_tendsto_atTop.const_mul (1 : ℝ)
  have hdiff0 :
      Tendsto (fun j => T (xseq (φ j)) - xseq (φ j)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun j => eps (φ j))
    · intro j
      exact hxseq_close (φ j)
    · exact hgap0
  have hzero : T x - x = 0 := tendsto_nhds_unique hdiff_tend hdiff0
  exact sub_eq_zero.mp hzero
end Freudenthal
end
end Chemotaxis.Paper1
end

section
namespace Chemotaxis.Paper1
open Set Finset Filter Topology
open Chemotaxis.Paper1.Freudenthal
noncomputable section
/-- Once the Schauder projection data have produced finite-dimensional cube
self-maps and local reconstruction estimates, exact finite-cube Brouwer gives
the locally-uniform approximate fixed sequence. -/
theorem localUniformApproxFixedPointSequence_of_cubeApproxData_brouwer
    {trap : (ℝ → ℝ) → Prop}
    {Tmap : (ℝ → ℝ) → ℝ → ℝ}
    (D : LocalUniformCubeApproxData trap Tmap) :
    ∃ seq : ℕ → ℝ → ℝ,
      (∀ N, trap (seq N)) ∧ LocallyUniformApproxFixed Tmap seq := by
  let a : ∀ N, Fin (D.dim N) → ℝ := fun N =>
    Classical.choose
      (Freudenthal.brouwer_fixedPoint_unitCube (D.maps N) (D.cont N))
  have ha : ∀ N, a N ∈ unitCube (D.dim N) := by
    intro N
    exact (Classical.choose_spec
      (Freudenthal.brouwer_fixedPoint_unitCube (D.maps N) (D.cont N))).1
  have hfix : ∀ N, D.Tfin N (a N) = a N := by
    intro N
    exact (Classical.choose_spec
      (Freudenthal.brouwer_fixedPoint_unitCube (D.maps N) (D.cont N))).2
  have hclose : ∀ N, ‖D.Tfin N (a N) - a N‖ ≤ D.eps N := by
    intro N
    have hzero : ‖D.Tfin N (a N) - a N‖ = 0 := by
      simp [hfix N]
    rw [hzero]
    exact (D.eps_pos N).le
  refine ⟨fun N => D.lift N (a N), ?_, ?_⟩
  · intro N
    exact D.lift_trap N (a N) (ha N)
  · intro R hR η hη
    have hlim := D.localError_tendsto R hR
    obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp hlim η hη
    have hev : ∀ᶠ N in atTop, dist (D.localError N R) 0 < η :=
      Filter.eventually_atTop.mpr ⟨N0, hN0⟩
    filter_upwards [hev] with N hN x hx
    have hNabs : |D.localError N R - 0| < η := by
      simpa [Real.dist_eq] using hN
    have herr : D.localError N R < η := by
      simpa [sub_zero, abs_of_nonneg (D.localError_nonneg N R)] using hNabs
    exact lt_of_le_of_lt (D.residual_le N (a N) (ha N) (hclose N) R hR x hx)
      herr
/-- Projected Schauder data are the finite-dimensional projection package:
`proj ∘ Tmap ∘ lift` is the finite cube map, and the residual estimate turns its
finite fixed point into a local-uniform approximate fixed point. -/
theorem localUniformApproxFixedPointSequence_of_schauderProjectionData
    {trap : (ℝ → ℝ) → Prop}
    {Tmap : (ℝ → ℝ) → ℝ → ℝ}
    (D : ProjectedCubeApproxData trap Tmap) :
    ∃ seq : ℕ → ℝ → ℝ,
      (∀ N, trap (seq N)) ∧ LocallyUniformApproxFixed Tmap seq :=
  localUniformApproxFixedPointSequence_of_cubeApproxData_brouwer
    D.toLocalUniformCubeApproxData
/-- Concrete-map version: projection data plus the committed compactness-limit
lemma yield an actual fixed point. -/
theorem localUniformFixedPoint_of_schauderProjectionData
    {trap : (ℝ → ℝ) → Prop} {Tmap : (ℝ → ℝ) → ℝ → ℝ}
    (hcont : LocalUniformContinuousOn trap Tmap)
    (hcompact : LocalUniformSequentiallyCompactRange trap Tmap)
    (D : ProjectedCubeApproxData trap Tmap) :
    ∃ U : ℝ → ℝ, trap U ∧ Tmap U = U := by
  rcases localUniformApproxFixedPointSequence_of_schauderProjectionData D with
    ⟨seq, hseq, happrox⟩
  exact hcompact.exists_fixed_of_approx_fixed hcont hseq happrox
end
end Chemotaxis.Paper1
end


