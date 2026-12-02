-- Prove2me | Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
-- name    : DeGiorgi_Holder_LocalBounds
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:51:15.561535+00:00
-- url     : https://prove2.me/theorems/2ce26f07-79f3-584d-92ee-1a02fc0b1c7e
-- title:
--   Local Bounds
-- statement:
--   Definitions and structural lemmas for Local Bounds, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/LocalBounds.lean

import Definitions.hex_03.hex_b3.Def_DeGiorgi_Harnack
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_0f.hex_d3.Def_DeGiorgi_Support_IterationConstants
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.Topology.Order.Lattice
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
noncomputable def moserDyadicRadius (n : ℕ) : ℝ :=
  (1 / 4 : ℝ) / (2 : ℝ) ^ n
noncomputable def ballMeasure (x : E) (r : ℝ) : Measure E :=
  volume.restrict (Metric.ball x r)
noncomputable def moserDyadicEssSup
    (u : E → ℝ) (x : E) (n : ℕ) : ℝ :=
  essSup u (ballMeasure x (moserDyadicRadius n))
noncomputable def moserDyadicEssInf
    (u : E → ℝ) (x : E) (n : ℕ) : ℝ :=
  essInf u (ballMeasure x (moserDyadicRadius n))
noncomputable def moserHolderNorm
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    (u : E → ℝ) (p₀ : ℝ) : ℝ :=
  A.1.Λ ^ ((d : ℝ) / (2 * p₀)) *
    (p₀ / (p₀ - 1)) ^ ((d : ℝ) / p₀) *
    (∫ z in Metric.ball (0 : E) 1, |u z| ^ p₀ ∂volume) ^ ((1 : ℝ) / p₀)
noncomputable def localMoserPrefactor (p₀ : ℝ) : ℝ :=
  (C_Moser d * (2 : ℝ) ^ (d : ℝ)) ^ ((1 : ℝ) / p₀)
noncomputable def positiveBallRepresentative
    (u : E → ℝ) (x₀ : E) (R δ : ℝ) : E → ℝ := by
  classical
  exact fun x =>
    if x ∈ Metric.ball x₀ R ∧ u x ≤ 0 then
      δ
    else
      u x
end DeGiorgi


