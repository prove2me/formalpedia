-- Prove2me | Definitions.hex_0f.hex_d3.Def_DeGiorgi_Support_IterationConstants
-- name    : DeGiorgi_Support_IterationConstants
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:47:47.390306+00:00
-- url     : https://prove2.me/theorems/0fd3aaf4-b165-582a-b88e-222c41ad37e5
-- title:
--   Iteration Constants
-- statement:
--   Definitions and structural lemmas for Iteration Constants, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Support/IterationConstants.lean

import Definitions.hex_2f.hex_45.Def_DeGiorgi_ScaledBallEstimates
import Definitions.hex_38.hex_9b.Def_DeGiorgi_WeakHarnack
set_option autoImplicit false
noncomputable section
namespace DeGiorgi
noncomputable def localMoserBase (d : ℕ) [NeZero d] : ℝ :=
  C_Moser d * (((d : ℝ) - 1) ^ (d : ℝ)) * ((4 : ℝ) ^ (d : ℝ))
noncomputable def localWeakHarnackBase (d : ℕ) [NeZero d] : ℝ :=
  C_weakHarnack_of d * ((d : ℝ) ^ (weak_harnack_decay_exp d))
end DeGiorgi


