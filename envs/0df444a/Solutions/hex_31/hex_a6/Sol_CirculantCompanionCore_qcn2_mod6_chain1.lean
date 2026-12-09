-- Prove2me | solution 1 for CirculantCompanionCore.qcn2_mod6_chain1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:42:24.62653+00:00
-- url     : https://prove2.me/submissions/6091e2d3-a9e5-4514-98bb-5334a03d5e44

import Definitions.hex_15.hex_ef.Def_CirculantCompanionSNFCore_8K59M6

open CirculantCompanionCore

theorem solution (e : Nat) :
    2 ^ e ∣ 2 ^ (e + 2) := by
  refine ⟨2 ^ 2, ?_⟩
  rw [Nat.pow_add]
