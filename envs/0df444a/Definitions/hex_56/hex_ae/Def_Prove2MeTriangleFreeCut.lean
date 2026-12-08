-- Prove2me | Definitions.hex_56.hex_ae.Def_Prove2MeTriangleFreeCut
-- name    : Prove2MeTriangleFreeCut
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T04:49:52.31864+00:00
-- url     : https://prove2.me/theorems/56aea5cc-1a19-5042-a82b-4d858d8593c4
-- title:
--   Erdős Problem 23 on bipartization of triangle-free graphs — definitions
-- statement:
--   Count ordered adjacent pairs whose endpoints have the same Boolean color. Each undirected monochromatic edge contributes twice.
-- source:
--   Erdős, triangle-free bipartization conjecture, Erdős Problems #23, https://www.erdosproblems.com/23

import Mathlib

namespace Prove2MeTriangleFreeCut

noncomputable def sameColorOrderedEdges {n : ℕ} (G : SimpleGraph (Fin n))
    (c : Fin n → Bool) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin n × Fin n)).filter
    (fun p => G.Adj p.1 p.2 ∧ c p.1 = c p.2)).card

end Prove2MeTriangleFreeCut


