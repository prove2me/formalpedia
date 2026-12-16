-- Prove2me | Definitions.hex_f8.hex_1f.Def_Chemotaxis_HigherDim_Existence_MildSolution
-- name    : Chemotaxis_HigherDim_Existence_MildSolution
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:12:36.967361+00:00
-- url     : https://prove2.me/theorems/f81fc997-f660-5f34-b1bb-796cfe3ddbd4
-- title:
--   Positive-time classical regularity of a mild trajectory
-- statement:
--   For a trajectory $U$ with values in the space of bounded continuous functions on $\overline\Omega$, in the setting of a Neumann heat evolution with fixed model parameters, the positive-time regularity conditions are
--   $$
--    t\mapsto U(t)\text{ is continuous on }(0,T)\text{ in the spatial second-order norm},\qquad U'(t)\text{ exists in the value space for every }t\in(0,T).
--   $$
--
--   These conditions specify the spatial and temporal regularity associated with the mild identity at positive interior times. They do not impose regularity at either time endpoint.
-- source:
--   Chemotaxis/HigherDim/Existence/MildSolution.lean, lines 549-569, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_f2.hex_09.Def_Chemotaxis_HigherDim_Existence_Nonlinearity
import Mathlib

set_option maxSynthPendingDepth 3

section
open Set Filter Topology MeasureTheory Laplacian
open scoped ContDiff BigOperators
namespace Chemotaxis.HigherDim.Existence
noncomputable section
variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}
/-- The precise positive-time classical properties obtained from the mild identity. -/
structure MildClassicalRegularity (H : NeumannHeat Ω φ) (P : Parameters)
    (T : ℝ) (U : ℝ → KFun Ω) : Prop where
  /-- Spatial second derivatives are continuous in the concrete second-order norm. -/
  spatial : C2TimeContinuous Ω (Ioo 0 T) U
  /-- The value-space derivative exists at every positive interior time. -/
  differentiable : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ U t
  /-- The value-space time derivative is continuous at positive times. -/
  derivative_continuous : ContinuousOn (deriv U) (Ioo 0 T)
  /-- The density has its required homogeneous Neumann trace. -/
  neumann : ∀ t ∈ Ioo 0 T, NeumannBC Ω φ (ambient Ω (U t))
  /-- The signal is continuous in the concrete second-order norm. -/
  signal_spatial :
    C2TimeContinuous Ω (Ioo 0 T) (fun t => signalValue H P (U t))
  /-- The signal solves the elliptic equation with the prescribed source. -/
  signal : ∀ t ∈ Ioo 0 T,
    IsSignal Ω φ P (ambient Ω (U t)) (ambient Ω (signalValue H P (U t)))
  /-- The expanded parabolic equation holds with the continuous derivative traces. -/
  equation : ∀ t ∈ Ioo 0 T, ∀ x ∈ closure Ω,
    ambient Ω (deriv U t) x =
      lapWithin Ω (ambient Ω (U t)) x + rawNonlinearForcing H P (U t) x
end
end Chemotaxis.HigherDim.Existence
end


