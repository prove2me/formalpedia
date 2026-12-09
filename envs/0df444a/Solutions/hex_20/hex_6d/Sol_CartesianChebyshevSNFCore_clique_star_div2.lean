-- Prove2me | solution 1 for CartesianChebyshevSNFCore.clique_star_div2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:38:08.206435+00:00
-- url     : https://prove2.me/submissions/d42eec34-c915-4add-a3de-78cbf799017a

import Definitions.hex_0f.hex_2b.Def_CartesianChebyshevSNFCore_8TQA96

open CartesianChebyshevSNFCore

theorem solution (a m : Nat) : (a + 1) * (a + m) ∣ a * ((a + 1) * (a + m)) :=
  ⟨a, Nat.mul_comm a _⟩
