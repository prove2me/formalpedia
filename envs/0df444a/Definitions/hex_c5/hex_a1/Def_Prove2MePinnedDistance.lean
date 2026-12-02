-- Prove2me | Definitions.hex_c5.hex_a1.Def_Prove2MePinnedDistance
-- name    : Prove2MePinnedDistance
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-02T05:04:24.600203+00:00
-- url     : https://prove2.me/theorems/c5a165a9-948f-52a7-b039-d41ed9e88f82
-- title:
--   A positive gap above one third for mean pinned distances — definitions
-- statement:
--   The plane is real Euclidean two-space. A pinned count is the cardinality of the set of distances to every other site. The two predicates say that no three distinct sites are collinear and that every circle contains at most three sites.
-- source:
--   Erdős, Some combinatorial and metric problems in geometry (1987), §1, equations (3)–(5); Erdős Problems #654, https://users.renyi.hu/~p_erdos/1987-27.pdf#page=2

import Mathlib

namespace Prove2MePinnedDistance

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def pinnedCount (P : Finset Plane) (p : Plane) : ℕ := by
  classical
  exact ((P.erase p).image (dist p)).card

def noFourCocircular (P : Finset Plane) : Prop :=
  ∀ (c : Plane) (r : ℝ), (P.filter (fun p => dist c p = r)).card ≤ 3

def noThreeCollinear (P : Finset Plane) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → a ≠ c → b ≠ c →
    ¬ Collinear ℝ ({a, b, c} : Set Plane)

end Prove2MePinnedDistance


