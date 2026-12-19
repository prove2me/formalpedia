-- Prove2me | solution 1 for P06_ANDEncodingIncidenceTreewidthBound
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T20:36:43.736265+00:00
-- url     : https://prove2.me/submissions/870669bf-6221-492c-8e8e-a62845d61ee3

import Definitions.hex_42.hex_c6.Def_P06_ANDEncodingTreewidthModel
import Theorems.hex_46.hex_9e.Thm_P06_GraphCrossSeparator
import Theorems.hex_19.hex_33.Thm_P06_MarkedSeparatorConverse

noncomputable section

open TreewidthEncoding MarkedIncidence GraphCross ANDEncodingTreewidth

theorem solution : ANDEncodingTreewidth.Statement := by
  classical
  intro V E W C I _ _ _ _ _ _ _ _ _ s t i o clauses hi ho hexact D
  have hbalanced : MarkedConverse.Balanced (sourceGraph s t) (5 * (D.width + 1)) := by
    intro U
    obtain ⟨root, L, Z, R, hp, hz, hbag, hl, hr⟩ :=
      (P06_GraphCrossSeparator s t i o clauses hi ho hexact).2 D U
    obtain ⟨hlz, hlr, hzr, hcover, hedge⟩ := hp
    refine ⟨L, Z, R, hlz, hlr, hzr, hcover, ?_, hl, hr, ?_⟩
    · intro x hx y hy hadj
      obtain ⟨_, e, he | he⟩ := hadj
      · exact (hedge e).1 ⟨he.1 ▸ hx, he.2 ▸ hy⟩
      · exact (hedge e).2 ⟨he.2 ▸ hx, he.1 ▸ hy⟩
    · exact hz.trans (Nat.mul_le_mul_left 5 hbag)
  obtain ⟨T, ft, de, G, hG⟩ :=
    P06_MarkedSeparatorConverse (sourceGraph s t) (5 * (D.width + 1)) hbalanced
  refine ⟨T, ft, de, G, ?_, ?_⟩ <;> omega

#print axioms solution
