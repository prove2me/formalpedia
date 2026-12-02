-- Prove2me | Definitions.hex_13.hex_bf.Def_Prove2MeCardinalBipartization
-- name    : Prove2MeCardinalBipartization
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-02T05:05:03.079975+00:00
-- url     : https://prove2.me/theorems/13bf24b8-68c9-5c22-9056-89fd49b9ecfa
-- title:
--   Erdős’s arbitrary-cardinal bipartization conjecture — definitions
-- statement:
--   Count the ordered pairs of vertices in a finite vertex set that are adjacent in the original simple graph and have the same Boolean color. Each relevant undirected edge contributes twice.
-- source:
--   Erdős, Problems and results on finite and infinite combinatorial analysis II (1982 reprint), §3, p. 137, https://users.renyi.hu/~p_erdos/1982-24.pdf#page=7

import Mathlib

namespace Prove2MeCardinalBipartization

universe u

noncomputable def orderedSameColorEdges {V : Type u} (G : SimpleGraph V)
    (S : Finset V) (c : V → Bool) : ℕ := by
  classical
  exact ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2 ∧ c p.1 = c p.2)).card

end Prove2MeCardinalBipartization


