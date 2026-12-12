-- Prove2me | Definitions.hex_c3.hex_d5.Def_MUT_QuadraticCovariance
-- name    : MUT_QuadraticCovariance
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:12:24.749013+00:00
-- url     : https://prove2.me/theorems/c3d5d79f-8d0e-5f0f-a3d3-3239e6ffa233
-- title:
--   Task risk and rank-one covariance updates
-- statement:
--   The covariance quadratic form, rank-one posterior covariance formula, total target-coordinate risk, and linear single-observation estimator risk are defined algebraically. Positive semidefiniteness and positive noise are theorem hypotheses.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), explicit mathematical extension dated 2026-12-02. https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . Exact assumptions and limits are reproduced in the mission.

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
open scoped BigOperators
noncomputable section
namespace MindUploadingTheory
def covQuadratic {n : ℕ} (C : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * C i j * x j
def covAction {n : ℕ} (C : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, C i j * x j
def sensorCovariance {n : ℕ} (C : Fin n → Fin n → ℝ)
    (c : Fin n → ℝ) (noise : ℝ) (i j : Fin n) : ℝ :=
  C i j - covAction C c i * covAction C c j / (noise + covQuadratic C c)
def taskCovarianceRisk {n k : ℕ} (C : Fin n → Fin n → ℝ)
    (K : Fin k → Fin n → ℝ) : ℝ := ∑ a, covQuadratic C (K a)
def linearSensorRisk {n k : ℕ} (C : Fin n → Fin n → ℝ)
    (K : Fin k → Fin n → ℝ) (c : Fin n → ℝ)
    (noise : ℝ) (a : Fin k → ℝ) : ℝ :=
  ∑ r, (covQuadratic C (fun i => K r i - a r * c i) + noise * (a r)^2)
end MindUploadingTheory


