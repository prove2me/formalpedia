-- Prove2me | Definitions.hex_3b.hex_8f.Def_DeGiorgi_Supersolutions_InverseIteration
-- name    : DeGiorgi_Supersolutions_InverseIteration
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:19:02.973498+00:00
-- url     : https://prove2.me/theorems/3b8f844f-ea69-58a8-9c57-5d492a2e35ca
-- title:
--   Inverse Iteration
-- statement:
--   Definitions and structural lemmas for Inverse Iteration, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/InverseIteration.lean

import Definitions.hex_a5.hex_2b.Def_DeGiorgi_Supersolutions_InverseOneStep
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
noncomputable def superIterIntegralInv
    {u : E → ℝ} (p₀ : ℝ) (n : ℕ) : ℝ :=
  ∫ x in Metric.ball (0 : E) (moserRadius n),
    |(u x)⁻¹| ^ moserExponentSeq d p₀ n ∂volume
noncomputable def superIterNormInv
    {u : E → ℝ} (p₀ : ℝ) (n : ℕ) : ℝ :=
  (superIterIntegralInv (d := d) (u := u) p₀ n) ^
    (1 / moserExponentSeq d p₀ n)
noncomputable def superStepConstInv
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    (p₀ : ℝ) (n : ℕ) : ℝ :=
  ((C_MoserAnchor d / (moserRadius n - moserRadius (n + 1)) ^ 2) *
    (A.1.Λ * (moserExponentSeq d p₀ n /
      (1 + moserExponentSeq d p₀ n)) ^ 2 + 1)) ^
    (1 / moserExponentSeq d p₀ n)
end DeGiorgi


