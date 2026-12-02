-- Prove2me | Definitions.hex_71.hex_09.Def_DeGiorgi_Supersolutions_StageOne
-- name    : DeGiorgi_Supersolutions_StageOne
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:21:23.364828+00:00
-- url     : https://prove2.me/theorems/7109ba23-0d53-5451-b522-fbfe10d6bdf4
-- title:
--   Stage One
-- statement:
--   Definitions and structural lemmas for Stage One, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/StageOne.lean

import Definitions.hex_eb.hex_eb.Def_DeGiorgi_Supersolutions_ForwardIteration
import Definitions.hex_3b.hex_8f.Def_DeGiorgi_Supersolutions_InverseIteration
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
noncomputable def weakHarnackForwardUpgradeLHS
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    (u : E → ℝ) (p q p₀ : ℝ) : ℝ :=
  (((C_weakHarnack0 d *
        (A.1.Λ * p₀ ^ 2 / (1 - q) ^ 2 + 1) ^ ((d : ℝ) / 2)) ^
          (1 / p₀)) *
      (∫ x in Metric.ball (0 : E) 1, |u x| ^ p₀ ∂volume) ^
        (1 / p₀)) ^ p
noncomputable def weakHarnackForwardUpgradeRHS
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    (u : E → ℝ) (p q : ℝ) : ℝ :=
  C_weakHarnack0Forward (d := d) hd *
    (A.1.Λ * p ^ 2 / (1 - q) ^ 2 + 1) ^ (((d : ℝ) * moserChi d) / 2) *
    ∫ x in Metric.ball (0 : E) 1, |u x| ^ p ∂volume
end DeGiorgi


