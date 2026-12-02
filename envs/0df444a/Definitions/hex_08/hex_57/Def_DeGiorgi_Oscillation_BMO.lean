-- Prove2me | Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
-- name    : DeGiorgi_Oscillation_BMO
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T16:11:02.763154+00:00
-- url     : https://prove2.me/theorems/08570f84-aa46-5f89-8f1b-241ac930e8b9
-- title:
--   BMO
-- statement:
--   Definitions and structural lemmas for BMO, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/BMO.lean

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
namespace DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
noncomputable def C_JN (d : ℕ) : ℝ :=
  16 * 36 ^ d
noncomputable def C_iter : ℝ := 1024
noncomputable def bmoNorm (u : E → ℝ) (U : Set E) : ℝ :=
  sSup {t : ℝ | ∃ (x₀ : E) (r : ℝ), 0 < r ∧
    Metric.closedBall x₀ r ⊆ U ∧
    t = (⨍ x in Metric.ball x₀ r, ‖u x - ⨍ y in Metric.ball x₀ r, u y ∂volume‖ ∂volume)}
structure JNBall (x₀ : E) (R : ℝ) where
  center : E
  radius : ℝ
  radius_pos : 0 < radius
  radius_le : radius ≤ R
  center_mem : center ∈ Metric.ball x₀ R
namespace JNBall
def carrier {x₀ : E} {R : ℝ} (b : JNBall x₀ R) : Set E :=
  Metric.ball b.center b.radius
def fivefold {x₀ : E} {R : ℝ} (b : JNBall x₀ R) : Set E :=
  Metric.ball b.center (5 * b.radius)
end JNBall
end DeGiorgi


