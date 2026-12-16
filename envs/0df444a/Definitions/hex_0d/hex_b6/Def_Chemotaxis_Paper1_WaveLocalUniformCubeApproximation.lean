-- Prove2me | Definitions.hex_0d.hex_b6.Def_Chemotaxis_Paper1_WaveLocalUniformCubeApproximation
-- name    : Chemotaxis_Paper1_WaveLocalUniformCubeApproximation
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:29:11.327275+00:00
-- url     : https://prove2.me/theorems/0db622f1-abe1-5018-8f43-7da8df30b17f
-- title:
--   Finite cube approximations of the wave map
-- statement:
--   The definitions describe finite-dimensional approximations of a map $T$ on real-valued profiles on $\mathbb R$. At each natural index $N$, the approximation uses a finite order cube, a continuous self-map of the cube, a lift into the prescribed profile class, positive error tolerances, and local residual control. The projected version also specifies a projection from profiles to finite vectors and local reconstruction estimates. Its associated cube map is
--   $$
--   T_N=P_N\circ T\circ L_N,
--   $$
--   where $P_N$ is the projection and $L_N$ is the lift.
--
--   These definitions specify data that convert a finite approximate fixed point into a lifted admissible profile with a locally uniform residual bound for the wave map.
-- source:
--   Chemotaxis/Paper1/WaveLocalUniformCubeApproximation.lean, lines 11-78, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_5e.hex_a8.Def_Chemotaxis_Paper1_BrouwerCube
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
open Filter Topology
open Chemotaxis.Paper1.Freudenthal
noncomputable section
/-- Finite order-cube approximation data for producing local-uniform approximate
fixed points.  The finite map `Tfin N` is the projected wave map on a cube,
`lift N` turns a cube vector into a profile in the trap, and `residual_le`
converts a finite approximate fixed point into a local-uniform residual bound. -/
structure LocalUniformCubeApproxData
    (trap : (ℝ → ℝ) → Prop)
    (Tmap : (ℝ → ℝ) → ℝ → ℝ) where
  dim : ℕ → ℕ
  Tfin : ∀ N, (Fin (dim N) → ℝ) → Fin (dim N) → ℝ
  lift : ∀ N, (Fin (dim N) → ℝ) → ℝ → ℝ
  eps : ℕ → ℝ
  localError : ℕ → ℝ → ℝ
  eps_pos : ∀ N, 0 < eps N
  maps : ∀ N, Set.MapsTo (Tfin N) (unitCube (dim N)) (unitCube (dim N))
  cont : ∀ N, ContinuousOn (Tfin N) (unitCube (dim N))
  lift_trap : ∀ N a, a ∈ unitCube (dim N) → trap (lift N a)
  localError_nonneg : ∀ N R, 0 ≤ localError N R
  localError_tendsto :
    ∀ R > 0, Tendsto (fun N => localError N R) atTop (𝓝 0)
  residual_le :
    ∀ N a, a ∈ unitCube (dim N) →
      ‖Tfin N a - a‖ ≤ eps N →
        ∀ R > 0, ∀ x, x ∈ Set.Icc (-R) R →
          |Tmap (lift N a) x - lift N a x| ≤ localError N R
/-- Projected finite-cube data.  This is the concrete wiring shape:
`Tfin N = proj N ∘ Tmap ∘ lift N`.  The remaining fields are the finite
order-cube mapping, continuity, and local reconstruction-error estimates. -/
structure ProjectedCubeApproxData
    (trap : (ℝ → ℝ) → Prop)
    (Tmap : (ℝ → ℝ) → ℝ → ℝ) where
  dim : ℕ → ℕ
  proj : ∀ N, (ℝ → ℝ) → Fin (dim N) → ℝ
  lift : ∀ N, (Fin (dim N) → ℝ) → ℝ → ℝ
  eps : ℕ → ℝ
  localError : ℕ → ℝ → ℝ
  eps_pos : ∀ N, 0 < eps N
  proj_trap : ∀ N u, trap u → proj N u ∈ unitCube (dim N)
  maps : ∀ N, Set.MapsTo
    (fun a => proj N (Tmap (lift N a))) (unitCube (dim N)) (unitCube (dim N))
  cont : ∀ N, ContinuousOn
    (fun a => proj N (Tmap (lift N a))) (unitCube (dim N))
  lift_trap : ∀ N a, a ∈ unitCube (dim N) → trap (lift N a)
  localError_nonneg : ∀ N R, 0 ≤ localError N R
  localError_tendsto :
    ∀ R > 0, Tendsto (fun N => localError N R) atTop (𝓝 0)
  residual_le :
    ∀ N a, a ∈ unitCube (dim N) →
      ‖proj N (Tmap (lift N a)) - a‖ ≤ eps N →
        ∀ R > 0, ∀ x, x ∈ Set.Icc (-R) R →
          |Tmap (lift N a) x - lift N a x| ≤ localError N R
def ProjectedCubeApproxData.toLocalUniformCubeApproxData
    {trap : (ℝ → ℝ) → Prop} {Tmap : (ℝ → ℝ) → ℝ → ℝ}
    (H : ProjectedCubeApproxData trap Tmap) :
    LocalUniformCubeApproxData trap Tmap where
  dim := H.dim
  Tfin := fun N a => H.proj N (Tmap (H.lift N a))
  lift := H.lift
  eps := H.eps
  localError := H.localError
  eps_pos := H.eps_pos
  maps := H.maps
  cont := H.cont
  lift_trap := H.lift_trap
  localError_nonneg := H.localError_nonneg
  localError_tendsto := H.localError_tendsto
  residual_le := H.residual_le
end
end Chemotaxis.Paper1
end


