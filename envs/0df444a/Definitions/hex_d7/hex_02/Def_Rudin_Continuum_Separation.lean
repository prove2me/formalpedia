-- Prove2me | Definitions.hex_d7.hex_02.Def_Rudin_Continuum_Separation
-- name    : Rudin_Continuum_Separation
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:14:37.961088+00:00
-- url     : https://prove2.me/theorems/d7026231-a92e-5e0e-a12b-96d3b6fe0cae
-- title:
--   Vertical cuts of a stage
-- statement:
--   For a stage with embedding $\varphi$ defines the vertical cut $\varphi(\{x_0\} \times [0, 1])$ (`cut`). Its intersection with $I$ is a separator of $I$ when $1 < x_0 < L - 1$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Separation.lean

import Mathlib
import Definitions.hex_36.hex_02.Def_Rudin_Continuum_Existence
import Definitions.hex_1c.hex_df.Def_Rudin_Continuum_Indec

open Set Metric Topology

namespace Erdos910.Rudin

namespace Chains

variable {E : Type} [MetricSpace E]

/-- The vertical cut `{x₀} × [0, 1]`, in the coordinates of a stage. -/
def Stage.cut (S : Stage E) (x₀ : ℝ) : Set E := S.φ '' ({x₀} ×ˢ Icc 0 1)

end Chains

namespace Plane

open Chains

end Plane

end Erdos910.Rudin


