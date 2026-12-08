-- Prove2me | Definitions.hex_cb.hex_ba.Def_Prove2MePrescribedPairCongestion
-- name    : Prove2MePrescribedPairCongestion
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:10:43.140897+00:00
-- url     : https://prove2.me/theorems/cbbac4ed-7dc3-54d7-b5bb-d02b52bf8b40
-- title:
--   Chen’s half-integral packing and covering theorem for prescribed vertex pairs — definitions
-- statement:
--   All terminals are distinct and each demand joins its two terminals. A route has no repeated vertices. Congestion counts the selected routes whose full vertex support contains a vertex, including endpoints.
-- source:
--   Shuyan Chen, Problem 6.5, first question, https://arxiv.org/pdf/2609.26158#page=14

import Mathlib

namespace Prove2MePrescribedPairCongestion

abbrev Demand (n k : ℕ) := Fin k × Bool ↪ Fin n

structure Route {n k : ℕ} (G : SimpleGraph (Fin n)) (d : Demand n k) (i : Fin k) where
  walk : G.Walk (d (i, false)) (d (i, true))
  simple : walk.IsPath

noncomputable def congestion {n k t : ℕ} {G : SimpleGraph (Fin n)}
    {d : Demand n k} {I : Fin t ↪ Fin k} (P : ∀ j, Route G d (I j)) (v : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j => v ∈ (P j).walk.support)).card

end Prove2MePrescribedPairCongestion


