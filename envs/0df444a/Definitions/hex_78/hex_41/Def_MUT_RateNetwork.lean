-- Prove2me | Definitions.hex_78.hex_41.Def_MUT_RateNetwork
-- name    : MUT_RateNetwork
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:04:39.536906+00:00
-- url     : https://prove2.me/theorems/784132e6-92ea-5860-87ff-1a08cb0f3a3f
-- title:
--   Finite recurrent rate dynamics and admissible trajectories
-- statement:
--   The activity model is tau*x'_i=-x_i+sigma(sum_j W_ij*x_j+b_i). The unit cube and continuous trajectories solving every component ODE at nonnegative times are explicit predicates.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), explicitly specified mathematical extension (2026-12-02). https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . Assumptions and restricted model are reproduced in the proposal.

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Ring.Finset
open scoped BigOperators
noncomputable section
namespace MindUploadingTheory
def rateVector {n : ℕ} (tau : ℝ) (W : Fin n → Fin n → ℝ)
    (b : Fin n → ℝ) (sigma : ℝ → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (-x i + sigma ((∑ j, W i j * x j) + b i)) / tau
def InRateCube {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∀ i, 0 ≤ x i ∧ x i ≤ 1
def IsRateTrajectory {n : ℕ} (tau : ℝ) (W : Fin n → Fin n → ℝ)
    (b : Fin n → ℝ) (sigma : ℝ → ℝ) (x : ℝ → Fin n → ℝ) : Prop :=
  Continuous x ∧ ∀ t, 0 ≤ t → ∀ i,
    HasDerivAt (fun s => x s i) (rateVector tau W b sigma (x t) i) t
end MindUploadingTheory


