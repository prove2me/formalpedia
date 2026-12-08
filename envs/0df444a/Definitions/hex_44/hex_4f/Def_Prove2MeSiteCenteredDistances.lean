-- Prove2me | Definitions.hex_44.hex_4f.Def_Prove2MeSiteCenteredDistances
-- name    : Prove2MeSiteCenteredDistances
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T04:49:37.272836+00:00
-- url     : https://prove2.me/theorems/444fca0e-4ef0-5b86-bb15-f65be7cb5b1c
-- title:
--   Erdős’s site-centered one-third pinned-distance question — definitions
-- statement:
--   The plane is real Euclidean two-space and a pinned count is the number of distinct distances after deleting the pin itself.
-- source:
--   Erdős (1987), §1, proposed relaxation after display (4), https://users.renyi.hu/~p_erdos/1987-27.pdf#page=2

import Mathlib

namespace Prove2MeSiteCenteredDistances

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def pinnedCount (P : Finset Plane) (p : Plane) : ℕ := by
  classical
  exact ((P.erase p).image (dist p)).card

end Prove2MeSiteCenteredDistances


