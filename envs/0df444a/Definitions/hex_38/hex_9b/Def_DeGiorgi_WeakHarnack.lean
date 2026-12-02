-- Prove2me | Definitions.hex_38.hex_9b.Def_DeGiorgi_WeakHarnack
-- name    : DeGiorgi_WeakHarnack
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:46:33.743156+00:00
-- url     : https://prove2.me/theorems/389b0573-14ac-5d79-80e5-714e1fd62d22
-- title:
--   Weak Harnack
-- statement:
--   Definitions and structural lemmas for Weak Harnack, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakHarnack.lean

import Definitions.hex_c9.hex_ad.Def_DeGiorgi_Supersolutions
import Definitions.hex_03.hex_73.Def_DeGiorgi_Crossover
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
noncomputable def weak_harnack_decay_exp (d : ℕ) [NeZero d] : ℝ :=
  ((d : ℝ) * moserChi d) / c_crossover' d
noncomputable def weakHarnackP0
    (A : NormalizedEllipticCoeff d (ball (0 : E) 1)) : ℝ :=
  c_crossover' d / A.1.Λ ^ ((1 : ℝ) / 2)
noncomputable def rescaledCoeff
    (A : NormalizedEllipticCoeff d (ball (0 : E) 1)) :
    NormalizedEllipticCoeff d (ball (0 : E) 1) :=
  rescaleNormalizedCoeffToUnitBall (d := d) (x₀ := (0 : E)) (R := 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2)
    (A.restrict (ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1)))
noncomputable def C_chainGeom (_hd : 2 < (d : ℝ)) : ℝ :=
  ((((1 / 2 : ℝ) ^ (-(d : ℝ))) + 1) ^ 2) *
    ((volume.real (ball (0 : E) (1 / 2 : ℝ)) + 1) ^ 2) *
    ((c_crossover' d ^ 2 + 1) ^
      ((((d : ℝ) * moserChi d) / 2) + ((d : ℝ) / 2)))
noncomputable def C_chainMain (hd : 2 < (d : ℝ)) : ℝ :=
  C_weakHarnack0Forward (d := d) hd * C_weakHarnack0 d ^ 3 *
    C_crossover' d * C_chainGeom (d := d) hd
noncomputable def C_chain (hd : 2 < (d : ℝ)) : ℝ :=
  C_chainMain (d := d) hd *
    (((1 - c_crossover' d) / 2) ^ ((d : ℝ) * moserChi d))⁻¹
noncomputable def C_weakHarnack (d : ℕ) [NeZero d] (hd : 2 < (d : ℝ)) : ℝ :=
  (C_chain (d := d) hd) ^ (1 / c_crossover' d)
set_option maxHeartbeats 755000
end DeGiorgi


