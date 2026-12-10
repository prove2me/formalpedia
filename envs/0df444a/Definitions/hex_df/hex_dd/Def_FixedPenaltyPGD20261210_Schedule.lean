-- Prove2me | Definitions.hex_df.hex_dd.Def_FixedPenaltyPGD20261210_Schedule
-- name    : FixedPenaltyPGD20261210_Schedule
-- status  : Definition
-- author  : @Somehow
-- created : 2026-12-10T10:33:51.339402+00:00
-- url     : https://prove2.me/theorems/dfdd6174-da5b-55d3-aec4-b61071bf102f
-- title:
--   Prescribed PGD stepsizes with a fixed convex penalty
-- statement:
--   Use the existing proper closed convex penalty and smooth convex loss model from the published PGD curve. For a finite prescribed schedule $\gamma_i\in(0,2/L)$, perform each proximal-gradient update with its own $\gamma_i$. The last executed gradient mapping has squared norm $\|x_{N-1}-x_N\|^2/\gamma_{N-1}^2$. Its ratio divides this by $L$ times the actual objective decrease, which is required to be positive. The reference penalty is scalar quadratic with the best strong-convexity modulus of the prescribed penalty.
-- source:
--   Exact Proximal Gradient Bounds for Every Fixed Convex Penalty, v2, Contribution 1; model inherited from https://prove2.me/theorems/74766593-41e8-45f7-ae2a-cb31e0cc04ec.

import Definitions.hex_f8.hex_88.Def_PGDMap20261031_PGD

open Filter
open scoped Topology

noncomputable section

namespace FixedPenaltyPGD20261210

open PGDMap20261031

def admissibleSchedule (L : ℝ) (N : ℕ) (gamma : ℕ → ℝ) : Prop :=
  ∀ i < N, 0 < gamma i ∧ gamma i < 2 / L

def scheduledTrajectory {d : ℕ} (r : Penalty d) (g : Space d → Space d)
    (gamma : ℕ → ℝ) (N : ℕ) (x : ℕ → Space d) : Prop :=
  (∀ i ≤ N, x i ∈ r.domain) ∧
    ∀ i < N, ∀ y ∈ r.domain,
      r.value (x (i + 1)) + ‖x (i + 1) - (x i - gamma i • g (x i))‖^2 / (2 * gamma i) ≤
        r.value y + ‖y - (x i - gamma i • g (x i))‖^2 / (2 * gamma i)

def finalResidual {d : ℕ} (gamma : ℕ → ℝ) (x : ℕ → Space d) (N : ℕ) : ℝ :=
  residualSquared (gamma (N - 1)) x N

def scheduledRatios {d : ℕ} (r : Penalty d) (L : ℝ) (N : ℕ) (gamma : ℕ → ℝ) : Set ℝ :=
  {v | ∃ (f : Space d → ℝ) (g : Space d → Space d) (x : ℕ → Space d),
    SmoothConvex f g L ∧ scheduledTrajectory r g gamma N x ∧
    0 < decrease r f x N ∧ v = finalResidual gamma x N / (L * decrease r f x N)}

def ScaledTraceTransfer : Prop :=
  ∀ (d : ℕ) (r : Penalty d) (L : ℝ) (N : ℕ) (gamma : ℕ → ℝ),
    IsPenalty r → NonSingleton r → 0 < L → 1 ≤ N → admissibleSchedule L N gamma →
    ∀ (f : Space 1 → ℝ) (g : Space 1 → Space 1) (x : ℕ → Space 1),
      SmoothConvex f g L →
      scheduledTrajectory (quadraticPenalty 1 (bestModulus r)) g gamma N x →
        ∃ (F : ℕ → Space d → ℝ) (G : ℕ → Space d → Space d)
          (xs : ℕ → ℕ → Space d) (scale : ℕ → ℝ),
          (∀ j, 0 < scale j ∧ SmoothConvex (F j) (G j) L ∧
            scheduledTrajectory r (G j) gamma N (xs j)) ∧
          Tendsto (fun j => finalResidual gamma (xs j) N / (scale j)^2)
            atTop (𝓝 (finalResidual gamma x N)) ∧
          Tendsto (fun j => decrease r (F j) (xs j) N / (scale j)^2)
            atTop (𝓝 (decrease (quadraticPenalty 1 (bestModulus r)) f x N))

def ScheduleRatioTransfer : Prop :=
  ∀ (d : ℕ) (r : Penalty d) (L : ℝ) (N : ℕ) (gamma : ℕ → ℝ),
    IsPenalty r → NonSingleton r → 0 < L → 1 ≤ N → admissibleSchedule L N gamma →
    ∀ u ∈ scheduledRatios (quadraticPenalty 1 (bestModulus r)) L N gamma,
      ∀ epsilon > (0 : ℝ), ∃ v ∈ scheduledRatios r L N gamma, |v - u| < epsilon

end FixedPenaltyPGD20261210


