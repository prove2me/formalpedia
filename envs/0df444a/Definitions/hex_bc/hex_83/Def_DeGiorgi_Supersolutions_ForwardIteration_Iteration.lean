-- Prove2me | Definitions.hex_bc.hex_83.Def_DeGiorgi_Supersolutions_ForwardIteration_Iteration
-- name    : DeGiorgi_Supersolutions_ForwardIteration_Iteration
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:19:53.192977+00:00
-- url     : https://prove2.me/theorems/bc83f10c-87a0-5b19-8a86-00b7bcd34be0
-- title:
--   Iteration
-- statement:
--   Definitions and structural lemmas for Iteration, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/ForwardIteration/Iteration.lean

import Definitions.hex_2e.hex_b6.Def_DeGiorgi_Supersolutions_ForwardIteration_OneStep
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
noncomputable def superIterIntegralFwd
    {u : E → ℝ} (p₀ : ℝ) (n : ℕ) : ℝ :=
  ∫ x in Metric.ball (0 : E) (moserRadius n),
    |u x| ^ moserExponentSeq d p₀ n ∂volume
noncomputable def superIterNormFwd
    {u : E → ℝ} (p₀ : ℝ) (n : ℕ) : ℝ :=
  (superIterIntegralFwd (d := d) (u := u) p₀ n) ^
    (1 / moserExponentSeq d p₀ n)
noncomputable def superStepConstFwd
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    (p₀ : ℝ) (n : ℕ) : ℝ :=
  ((C_MoserAnchor d / (moserRadius n - moserRadius (n + 1)) ^ 2) *
    (A.1.Λ * (moserExponentSeq d p₀ n /
      (1 - moserExponentSeq d p₀ n)) ^ 2 + 1)) ^
    (1 / moserExponentSeq d p₀ n)
end DeGiorgi


