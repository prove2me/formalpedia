-- Prove2me | Definitions.hex_c1.hex_77.Def_OAI_Combinatorics_HoneycombCorridor_BoundaryFlux
-- name    : OAI_Combinatorics_HoneycombCorridor_BoundaryFlux
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-18T11:20:16.384921+00:00
-- url     : https://prove2.me/theorems/c1773f29-f175-4920-bcd9-3c5458ae3564
-- title:
--   Strip geometry, lateral masses and direction codes
-- statement:
--   The honeycomb lattice has vertices $\mathrm{up}(i,j)$ and $\mathrm{down}(i,j)$ with $i,j\in\mathbb Z$; $\mathrm{up}(i,j)$ is adjacent to $\mathrm{down}(i,j-1)$, $\mathrm{down}(i,j)$ and $\mathrm{down}(i-1,j)$, reached through slots $0,1,2$. The critical activity is $\lambda=1/(2\cos(\pi/8))$. A germ $g=(v,k)$ is a vertex together with the slot $k$ of the edge through which the walk entered $v$, and a walk from $g$ is encoded by a word $w\in\{\text{left},\text{right}\}^*$ of turns. Positions: $\mathrm{up}(i,j)$ has horizontal coordinate $i+j/2$ and $\mathrm{down}(i,j)$ has $i+j/2+\frac12$.
--
--   1. **Source.** The bottom source is the germ $(\mathrm{up}(0,0),0)$, entering the origin from below. A source exit $w\in\mathrm{sourceExits}(D,g)$ is a stopped word from $g$ ending outside $D$.
--   2. **Strip.** A vertex is in the strip of height $h$ if its layer $j$ satisfies $0\le j<h$.
--   3. **Lateral masses.** A word reaches distance $t$ if some traced vertex has $|x|\ge t$. For a domain $D$,
--   $$
--   \mathrm{lateralMass}(D,t)=\sum_{w}\lambda^{|w|},\qquad\mathrm{lateralLengthMass}(D,t)=\sum_{w}|w|\,\lambda^{|w|},
--   $$
--   both summed over source exits from the bottom source that reach distance $t$.
--   4. **Direction code.** Each germ gets a code in $\{0,\dots,5\}$ recording the direction of its incoming edge in units of $\pi/3$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/HoneycombCorridor/BoundaryFlux.lean

-- Generated from openai/math@1581d4c lean/OAI/Combinatorics/HoneycombCorridor/BoundaryFlux.lean by skeleton subtraction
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
import Definitions.hex_f5.hex_e7.Def_OAI_Combinatorics_HoneycombCorridor_Convexity
import Definitions.hex_73.hex_93.Def_OAI_Combinatorics_HoneycombCorridor_FaceBoundary
import Definitions.hex_6c.hex_de.Def_OAI_Combinatorics_HoneycombCorridor_BoundaryCharge
import Definitions.hex_4e.hex_5c.Def_OAI_Combinatorics_HoneycombCorridor_BoundaryContainment
import Definitions.hex_d6.hex_19.Def_OAI_Combinatorics_HoneycombCorridor_BoundaryArcs
import Definitions.hex_74.hex_2d.Def_OAI_Combinatorics_HoneycombCorridor_ConvexDomains
import Definitions.hex_03.hex_6a.Def_OAI_Combinatorics_HoneycombCorridor_VisitRecursion

namespace OAI

noncomputable section

namespace PolynomialVacuumBridge.Corridor

@[simp] theorem mem_sourceExits (D : Finset Vertex) (g : Germ) (w : List Bool) :
    w ∈ sourceExits D g ↔ Stopped D g w ∧ (terminalGerm g w).1 ∉ D := by
  classical
  simp [sourceExits,mem_leaves_iff]

def bottomSource : Germ := (.up 0 0,0)

def InStrip (h : ℕ) (v : Vertex) : Prop := 0 ≤ boxIndex v 0 ∧ boxIndex v 0 < (h : ℤ)

noncomputable def reachesDistance (t : ℝ) (w : List Bool) : Prop :=
  ∃ v ∈ traced bottomSource w, t ≤ |(position v).1|

noncomputable def lateralMass (D : Finset Vertex) (t : ℝ) : ℝ := by
  classical
  exact ∑ w ∈ sourceExits D bottomSource,
    if reachesDistance t w then criticalActivity ^ w.length else 0

noncomputable def lateralLengthMass (D : Finset Vertex) (t : ℝ) : ℝ := by
  classical
  exact ∑ w ∈ sourceExits D bottomSource,
    if reachesDistance t w then (w.length : ℝ) * criticalActivity ^ w.length else 0

def directionCode (g : Germ) : ℤ := match g.1 with
  | .up _ _ => if g.2 = 0 then 0 else if g.2 = 1 then 2 else 4
  | .down _ _ => if g.2 = 0 then 3 else if g.2 = 1 then 5 else 1

end PolynomialVacuumBridge.Corridor

end

end OAI


