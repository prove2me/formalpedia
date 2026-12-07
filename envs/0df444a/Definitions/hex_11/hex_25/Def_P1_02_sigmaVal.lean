-- Prove2me | Definitions.hex_11.hex_25.Def_P1_02_sigmaVal
-- name    : P1_02_sigmaVal
-- status  : Definition
-- author  : @TruthEngine
-- created : 2026-12-07T01:41:15.161716+00:00
-- url     : https://prove2.me/theorems/1125ac2d-150a-5add-ac2e-bb593aa464af
-- title:
--   sigmaVal

import Mathlib

namespace P1_02
open SimpleGraph
variable {V : Type} [Fintype V]

/-- `σ(G) := max_{xy ∈ E(G)} {deg(x) + deg(y) - 1}` (`0` for an edgeless graph). -/
def sigmaVal (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ((Finset.univ : Finset (V × V)).filter (fun q => G.Adj q.1 q.2)).sup
    (fun q => G.degree q.1 + G.degree q.2 - 1)
end P1_02


