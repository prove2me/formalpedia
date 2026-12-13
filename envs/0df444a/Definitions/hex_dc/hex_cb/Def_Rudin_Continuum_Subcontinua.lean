-- Prove2me | Definitions.hex_dc.hex_cb.Def_Rudin_Continuum_Subcontinua
-- name    : Rudin_Continuum_Subcontinua
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:17:48.985632+00:00
-- url     : https://prove2.me/theorems/dccb8e19-0e89-5f72-a7d7-b3a69fad81c3
-- title:
--   Subsets of I in the coordinates of a stage
-- statement:
--   For $X \subseteq I$ and a stage $t$ defines $X_t$, the set $X$ in the coordinates of the stage of $\Gamma_t$ (`pre`). Used to show that proper subcontinua meet sections in countably many components.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Subcontinua.lean

import Mathlib
import Definitions.hex_37.hex_e4.Def_Rudin_Continuum_Chart

open Set Metric Topology Fin.CommRing

namespace Erdos910.Rudin

noncomputable section

section generic

variable {Z : Type*} [TopologicalSpace Z]

end generic

namespace Plane

open Chains
open RudinSeq (Section)

/-- `X`, in the coordinates of the stage of `Γ t`. -/
def pre (X : Set E) (t : ℕ) : Set (ℝ × ℝ) := {p | p ∈ rect (stage t).L ∧ (stage t).φ p ∈ X}

end Plane

end

end Erdos910.Rudin


