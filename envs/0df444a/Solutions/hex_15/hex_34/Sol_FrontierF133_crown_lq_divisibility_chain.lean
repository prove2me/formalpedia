-- Prove2me | solution 1 for FrontierF133.crown_lq_divisibility_chain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:27:29.542519+00:00
-- url     : https://prove2.me/submissions/2025989c-b7d9-475d-9cd9-f9435d8e7707

import Definitions.hex_cd.hex_55.Def_CrownMobiusSNFCore_8X88DZ

open FrontierF133

theorem solution (n : Nat) :
    (n - 2) ∣ (n * (n - 2)) ∧ (n * (n - 2)) ∣ (n * (n - 1) * (n - 2)) := by
  constructor
  · exact ⟨n, Nat.mul_comm n (n - 2)⟩
  · refine ⟨n - 1, ?_⟩
    rw [Nat.mul_assoc, Nat.mul_comm (n - 1) (n - 2), ← Nat.mul_assoc]
