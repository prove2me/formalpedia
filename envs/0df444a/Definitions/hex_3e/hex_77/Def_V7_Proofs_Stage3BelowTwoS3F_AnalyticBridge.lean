-- Prove2me | Definitions.hex_3e.hex_77.Def_V7_Proofs_Stage3BelowTwoS3F_AnalyticBridge
-- name    : V7_Proofs_Stage3BelowTwoS3F_AnalyticBridge
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:25:33.968851+00:00
-- url     : https://prove2.me/theorems/3e7723fc-356d-5ec0-a740-f9e638440f37
-- title:
--   Analytic Bridge
-- statement:
--   Definitions and structural lemmas for Analytic Bridge, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/AnalyticBridge.lean

import Definitions.hex_64.hex_1c.Def_V7_Proofs_Stage3BelowTwoS3F_Normalization
import Mathlib.Topology.MetricSpace.HausdorffDistance
set_option autoImplicit true
namespace V7.Stage3BelowTwoS3F
abbrev LpSpace (p : ℝ) (d : ℕ) :=
  PiLp (ENNReal.ofReal p) (fun _ : Fin d => ℝ)
end V7.Stage3BelowTwoS3F


