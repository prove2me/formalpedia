-- Prove2me | Definitions.hex_66.hex_69.Def_Rudin_Composants
-- name    : Rudin_Composants
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:11:01.054283+00:00
-- url     : https://prove2.me/theorems/6669efb2-aee2-5232-a990-9ff3df5f5850
-- title:
--   Closed pieces of composants
-- statement:
--   For a set $K$ in a metric space, points $q, p$ and $r > 0$, defines $\operatorname{piece}(K, q, r, p)$ as the closure of the connected component of $p$ in $K \setminus B(q, r)$ (`piece`). Composants are countable unions of such pieces.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Composants.lean

import Mathlib
import Definitions.hex_89.hex_0a.Def_Rudin_Continua

open Set Metric Topology

namespace Erdos910.Rudin

variable {E : Type*} [MetricSpace E] {K : Set E}

/-- The closed pieces from which composants are built. -/
def piece (K : Set E) (q : E) (r : ℝ) (p : E) : Set E :=
  closure (connectedComponentIn (K \ ball q r) p)

end Erdos910.Rudin


