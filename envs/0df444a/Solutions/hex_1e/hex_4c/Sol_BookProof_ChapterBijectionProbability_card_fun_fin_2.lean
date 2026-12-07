-- Prove2me | solution 2 for BookProof.ChapterBijectionProbability.card_fun_fin
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:27:39.300471+00:00
-- url     : https://prove2.me/submissions/43b0613c-b046-4649-98a6-d1f7db1e5d81

-- Generated from ChapterBijectionProbability.lean — theorem BookProof.ChapterBijectionProbability.card_fun_fin
import Mathlib
import Definitions.hex_42.hex_f3.Def_ChapterBijectionProbability
open BookProof.ChapterBijectionProbability


open scoped Nat
open Filter Asymptotics
theorem solution (n : ℕ) : Fintype.card (Fin n → Fin n) = n ^ n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
