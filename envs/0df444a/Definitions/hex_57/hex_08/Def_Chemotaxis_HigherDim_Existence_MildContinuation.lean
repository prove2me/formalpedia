-- Prove2me | Definitions.hex_57.hex_08.Def_Chemotaxis_HigherDim_Existence_MildContinuation
-- name    : Chemotaxis_HigherDim_Existence_MildContinuation
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:25:04.951277+00:00
-- url     : https://prove2.me/theorems/5708c5f7-b1cb-5bff-91ee-77f98fed473a
-- title:
--   Time Translation, Splicing and Reachable Mild-Solution Horizons
-- statement:
--   For trajectories in $C(\overline{\Omega})$, translation by $s$ gives $t\mapsto U(s+t)$. At a cut $r$ strictly inside the overlap, the splice is
--
--   $$
--   W(t)=\begin{cases}
--   U(t),&t\le r,\\
--   V(t-s),&t>r.
--   \end{cases}
--   $$
--
--   For fixed Neumann heat evolution, parameters and datum $f$, the reachable set consists of all $T>0$ for which there exists a mild trajectory with initial datum $f$ on $[0,T)$. When this set is bounded above, its supremum is the candidate finite endpoint. The bundle also introduces a trajectory whose value at each time is taken from a mild trajectory reaching that time if one exists, and is $f$ otherwise.
--
--   Time translation puts a restarted trajectory on the original time scale, and splicing specifies how the two trajectories are joined. The reachability definitions describe the available lifetimes and give a candidate endpoint from them without asserting that it is attained.
-- source:
--   Chemotaxis/HigherDim/Existence/MildContinuation.lean, lines 19-502, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_84.hex_e1.Def_Chemotaxis_HigherDim_Existence_MildClass
import Mathlib

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set Filter Topology
noncomputable section
namespace Chemotaxis.HigherDim.Existence
variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}
/-- Translation of a Banach-valued trajectory in time. -/
def timeShift (s : ℝ) (U : ℝ → KFun Ω) : ℝ → KFun Ω :=
  fun t => U (s + t)
/-- Splice a restarted trajectory after a cut lying strictly inside the overlap. -/
def spliceAt (s r : ℝ) (U V : ℝ → KFun Ω) : ℝ → KFun Ω :=
  fun t => if t ≤ r then U t else V (t - s)
/-- Positive horizons attained by solutions in the constructed mild class. -/
def reachableHorizons (H : NeumannHeat Ω φ) (P : Parameters) (f : KFun Ω) : Set ℝ :=
  {T | 0 < T ∧ ∃ U : ℝ → KFun Ω, IsMildSolution H P T f U}
/-- The candidate finite endpoint, used only when the reachable set is bounded above. -/
def finiteReachableHorizon (H : NeumannHeat Ω φ) (P : Parameters) (f : KFun Ω) : ℝ :=
  sSup (reachableHorizons H P f)
/-- Choose a trajectory through each time if one reaches that time, and otherwise use f. -/
def coherentTrajectory (H : NeumannHeat Ω φ) (P : Parameters) (f : KFun Ω) :
    ℝ → KFun Ω := by
  classical
  exact fun t =>
    if h : ∃ U : ℝ → KFun Ω, ∃ T : ℝ,
        0 < T ∧ t < T ∧ IsMildSolution H P T f U
    then (Classical.choose h) t
    else f
end Chemotaxis.HigherDim.Existence
end
end


