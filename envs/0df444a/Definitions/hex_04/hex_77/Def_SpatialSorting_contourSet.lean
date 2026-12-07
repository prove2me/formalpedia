-- Prove2me | Definitions.hex_04.hex_77.Def_SpatialSorting_contourSet
-- name    : SpatialSorting_contourSet
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-11-06T01:44:40.180422+00:00
-- url     : https://prove2.me/theorems/04770097-e995-4266-a753-d26f491a3d55
-- title:
--   The contour set $\Gamma(\sigma)$ of a configuration
-- statement:
--   For $\sigma\in\Omega_{D_L}$, extended by $0$ to $\Lambda^\infty$, $\Gamma(\sigma)$ is its set of contours. Its support $\overline\Gamma(\sigma)$ lies in $D_L\setminus\mathsf L_0$ (Eq. (13)), and $\mathcal H(\Gamma(\sigma))=H(\sigma)$.
-- source:
--   Calvert, Oh, Randall, Spatial Sorting and the Geometry of Lattice Spin Systems at Fixed Magnetization, STOC 2027 submission manuscript (sha256 4d4d4b7d…7fae), unnumbered (Contours and contour sets; p.19), p. 14 (PDF p. 15)

import Mathlib
import Definitions.hex_03.hex_be.Def_SpatialSorting_D
import Definitions.hex_3c.hex_4a.Def_SpatialSorting_I
import Definitions.hex_6f.hex_59.Def_SpatialSorting_Coloring
import Definitions.hex_15.hex_73.Def_SpatialSorting_extendBy
import Definitions.hex_01.hex_db.Def_SpatialSorting_Contour
import Definitions.hex_1c.hex_ba.Def_SpatialSorting_contoursOn
open Classical Filter Topology

namespace SpatialSorting

/-- `Γ(σ)` for `σ ∈ Ω_{D_L}`, extended by 0 to `Λ^∞`.

Calvert, Oh, Randall, *Spatial Sorting and the Geometry of Lattice Spin Systems at Fixed Magnetization*, STOC 2027 submission manuscript (sha256 4d4d4b7d…7fae), unnumbered (Contours and contour sets; p.19), p. 14 (PDF p. 15). -/
noncomputable def contourSet {q L : ℕ} [NeZero q] (σ : Coloring q L) : Finset (Contour q) :=
  contoursOn (D L) (extendBy 0 (I L) σ)

end SpatialSorting


