-- Prove2me | Definitions.hex_b8.hex_76.Def_Prove2MePrescribedParityCongestion
-- name    : Prove2MePrescribedParityCongestion
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:11:11.617962+00:00
-- url     : https://prove2.me/theorems/b8769518-0f54-57c1-b9a6-351a95f452ef
-- title:
--   Chen’s half-integral packing and covering theorem for individual path parities — definitions
-- statement:
--   True requests even length and false requests odd length. A simple path includes both terminals in its support. The congestion bound counts distinct demands selected by an injection.
-- source:
--   Shuyan Chen, Problem 6.5, second question, https://arxiv.org/pdf/2609.26158#page=14

import Mathlib

namespace Prove2MePrescribedParityCongestion

abbrev Demand (n k : ℕ) := Fin k × Bool ↪ Fin n

structure Route {n k : ℕ} (G : SimpleGraph (Fin n)) (d : Demand n k) (i : Fin k) where
  walk : G.Walk (d (i, false)) (d (i, true))
  simple : walk.IsPath

def Eligible {n k : ℕ} {G : SimpleGraph (Fin n)} {d : Demand n k} {i : Fin k}
    (even : Fin k → Bool) (p : Route G d i) : Prop :=
  Even p.walk.length ↔ even i = true

noncomputable def congestion {n k t : ℕ} {G : SimpleGraph (Fin n)}
    {d : Demand n k} {I : Fin t ↪ Fin k} (P : ∀ j, Route G d (I j)) (v : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j => v ∈ (P j).walk.support)).card

end Prove2MePrescribedParityCongestion


