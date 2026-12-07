-- Prove2me | solution 2 for BookProof.BrstReducedTransfer.mem_physicalStates
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:00:54.837803+00:00
-- url     : https://prove2.me/submissions/de2c1c60-73c7-4565-bcee-a19805d76159

-- Generated from ChapterBrstReducedTransfer.lean — theorem BookProof.BrstReducedTransfer.mem_physicalStates
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_e3.hex_b5.Def_ChapterBrstReducedTransfer
open BookProof.BrstReducedTransfer



open BookProof BookProof.ChapterStoneResolvent


variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

variable (Om : H →L[ℂ] H)
theorem solution {x : H} : x ∈ physicalStates Om ↔ Om x = 0 := by 
  exact Iff.rfl
