-- Prove2me | Definitions.hex_03.hex_b3.Def_DeGiorgi_Harnack
-- name    : DeGiorgi_Harnack
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:48:18.58716+00:00
-- url     : https://prove2.me/theorems/03b3d647-a315-5a04-901c-008476acbb82
-- title:
--   Harnack
-- statement:
--   Definitions and structural lemmas for Harnack, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Harnack.lean

import Definitions.hex_2c.hex_e4.Def_DeGiorgi_DeGiorgiIteration
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
import Definitions.hex_38.hex_9b.Def_DeGiorgi_WeakHarnack
import Definitions.hex_22.hex_ce.Def_DeGiorgi_FiniteCover
import Definitions.hex_2f.hex_45.Def_DeGiorgi_ScaledBallEstimates
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_0f.hex_d3.Def_DeGiorgi_Support_IterationConstants
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Compactness.Compact
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
set_option maxHeartbeats 5000000
noncomputable def harnack_q (d : ℕ) [NeZero d] : ℝ :=
  ((d : ℝ) - 1) / (d : ℝ)
noncomputable def harnack_p (d : ℕ) [NeZero d] : ℝ :=
  ((d : ℝ) - 1) / ((d : ℝ) - 2)
noncomputable def C_harnack (d : ℕ) [NeZero d] : ℝ :=
  17 *
    (((d : ℝ) - 2) / ((d : ℝ) - 1) *
        Real.log
          (C_Moser d * (((d : ℝ) - 1) ^ (d : ℝ)) * ((4 : ℝ) ^ (d : ℝ))) +
      (d : ℝ) +
      Real.log (C_weakHarnack_of d * ((d : ℝ) ^ (weak_harnack_decay_exp d))))
noncomputable def C_holder_Moser (d : ℕ) [NeZero d] : ℝ :=
  (256 : ℝ) *
    (|C_harnack d| +
      C_Moser d * (((d : ℝ) - 1) ^ (d : ℝ)) * ((4 : ℝ) ^ (d : ℝ)) +
      C_Moser d * ((2 : ℝ) ^ (d : ℝ)) +
      C_weakHarnack_of d * ((d : ℝ) ^ (d : ℝ)) + 8)
noncomputable def quarterBallInf
    (u : E → ℝ) (c : E) : ℝ :=
  essInf (fun z : E => u (c + (1 / 2 : ℝ) • z))
    (volume.restrict (Metric.ball (0 : E) (1 / 4 : ℝ)))
noncomputable def localHarnackConstant
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1)) : ℝ :=
  (localMoserBase d * A.1.Λ ^ ((d : ℝ) / 2)) ^ ((harnack_p d)⁻¹) *
    localWeakHarnackBase d ^ (A.1.Λ ^ ((1 : ℝ) / 2))
noncomputable def harnackChainCenter (c y : E) (n : ℕ) : E :=
  AffineMap.lineMap c y ((n : ℝ) / 16)
end DeGiorgi


