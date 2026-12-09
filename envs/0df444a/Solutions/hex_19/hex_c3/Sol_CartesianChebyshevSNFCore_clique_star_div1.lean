-- Prove2me | solution 1 for CartesianChebyshevSNFCore.clique_star_div1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:37:51.453455+00:00
-- url     : https://prove2.me/submissions/0bfafa86-e681-4b60-bf90-d41c5a3605eb

import Definitions.hex_0f.hex_2b.Def_CartesianChebyshevSNFCore_8TQA96

open CartesianChebyshevSNFCore

theorem solution (a m : Nat) : (a + 1) ∣ (a + 1) * (a + m) :=
  ⟨a + m, rfl⟩
