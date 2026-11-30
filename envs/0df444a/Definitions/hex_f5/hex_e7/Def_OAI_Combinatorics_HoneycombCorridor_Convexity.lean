-- Prove2me | Definitions.hex_f5.hex_e7.Def_OAI_Combinatorics_HoneycombCorridor_Convexity
-- name    : OAI_Combinatorics_HoneycombCorridor_Convexity
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-18T11:02:32.940717+00:00
-- url     : https://prove2.me/theorems/f5e7f395-0a27-4e57-b177-fa964a954ee8
-- title:
--   Box indices of honeycomb vertices and star faces of a domain
-- statement:
--   Integer coordinates describing convex regions of the honeycomb lattice.
--
--   1. **Box indices.** Each vertex has three integer indices, one per lattice direction:
--   $$
--   \mathrm{boxIndex}(\mathrm{up}(i,j))=(j,\ i,\ i+j),\qquad\mathrm{boxIndex}(\mathrm{down}(i,j))=(j,\ i,\ i+j+1).
--   $$
--   2. **Boxes.** For integer bounds $\ell,h:\{0,1,2\}\to\mathbb Z$, a vertex is in the box if $\ell_k\le\mathrm{boxIndex}(v)_k<h_k$ for all three directions $k$. Index $0$ is the layer, so the box with only direction $0$ constrained is a horizontal strip.
--   3. **Star faces.** For a finite vertex set $D$, $\mathrm{starFaces}(D)$ is the set of all faces adjacent to some vertex of $D$, i.e. the left faces of the three germs at each $v\in D$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/HoneycombCorridor/Convexity.lean

-- Generated from openai/math@1581d4c lean/OAI/Combinatorics/HoneycombCorridor/Convexity.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the HoneycombBridgeFiniteness mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Mathlib
import Definitions.hex_67.hex_8d.Def_HoneycombBridgeFiniteness
import Definitions.hex_1a.hex_ef.Def_OAI_Combinatorics_HoneycombCorridor_Basic
import Definitions.hex_a3.hex_71.Def_OAI_Combinatorics_HoneycombCorridor_Excursions
import Definitions.hex_e4.hex_3b.Def_OAI_Combinatorics_HoneycombCorridor_IntegerPotential
import Definitions.hex_4c.hex_b6.Def_OAI_Combinatorics_HoneycombCorridor_EdgeFlow
import Definitions.hex_db.hex_58.Def_OAI_Combinatorics_HoneycombCorridor_Contours
import Definitions.hex_21.hex_9b.Def_OAI_Combinatorics_HoneycombCorridor_Cells
import Definitions.hex_05.hex_2b.Def_OAI_Combinatorics_HoneycombCorridor_RationalPotential
import Definitions.hex_f7.hex_61.Def_OAI_Combinatorics_HoneycombCorridor_Currents
import Definitions.hex_82.hex_c0.Def_OAI_Combinatorics_HoneycombCorridor_PotentialSupport
import Definitions.hex_6e.hex_d4.Def_OAI_Combinatorics_HoneycombCorridor_Incidence
import Definitions.hex_db.hex_9d.Def_OAI_Combinatorics_HoneycombCorridor_Curvature
import Definitions.hex_31.hex_05.Def_OAI_Combinatorics_HoneycombCorridor_Polygons
import Definitions.hex_c0.hex_29.Def_OAI_Combinatorics_HoneycombCorridor_CollisionPhase
import Definitions.hex_b6.hex_91.Def_OAI_Combinatorics_HoneycombCorridor_CycleSplice
import Definitions.hex_e6.hex_b8.Def_OAI_Combinatorics_HoneycombCorridor_CollisionHistories
import Definitions.hex_c0.hex_cf.Def_OAI_Combinatorics_HoneycombCorridor_PolygonGeometry
import Definitions.hex_e5.hex_9c.Def_OAI_Combinatorics_HoneycombCorridor_CollisionCancellation
import Definitions.hex_fd.hex_e1.Def_OAI_Combinatorics_HoneycombCorridor_Traversals
import Definitions.hex_7e.hex_6f.Def_OAI_Combinatorics_HoneycombCorridor_ReturnCycles
import Definitions.hex_03.hex_c8.Def_OAI_Combinatorics_HoneycombCorridor_CollisionStems
import Definitions.hex_ba.hex_88.Def_OAI_Combinatorics_HoneycombCorridor_CollisionGrouping

namespace OAI

noncomputable section

namespace PolynomialVacuumBridge.Corridor

def boxIndex : Vertex → Fin 3 → ℤ
  | .up i j, k => if k = 0 then j else if k = 1 then i else i+j
  | .down i j, k => if k = 0 then j else if k = 1 then i else i+j+1

def BoxMem (lo hi : Fin 3 → ℤ) (v : Vertex) : Prop :=
  ∀ k, lo k ≤ boxIndex v k ∧ boxIndex v k < hi k

def starFaces (D : Finset Vertex) : Finset FaceIndex :=
  D.biUnion fun v => Finset.univ.image fun k : Fin 3 => leftFace (v,k)

end PolynomialVacuumBridge.Corridor

end

end OAI


