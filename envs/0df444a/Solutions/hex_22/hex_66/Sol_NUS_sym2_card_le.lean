-- Prove2me | solution 1 for NUS.sym2_card_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:41:51.795063+00:00
-- url     : https://prove2.me/submissions/e2bb5614-559c-4aac-9060-65ac191debc8

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply

set_option autoImplicit false
open NUS
universe u
variable {V : Type*} [Fintype V] [DecidableEq V]
omit [Fintype V]
namespace NUS
theorem _root_.solution (z : Sym2 V) (s : Finset V) (h : ∀ v ∈ s, v ∈ z) : s.card ≤ 2 := by
  induction z using Sym2.inductionOn with
  | hf x y =>
    have hsub : s ⊆ ({x, y} : Finset V) := by
      intro v hv
      rcases Sym2.mem_iff.mp (h v hv) with h1 | h1 <;> simp [h1]
    calc s.card ≤ ({x, y} : Finset V).card := Finset.card_le_card hsub
      _ ≤ 2 := le_trans (Finset.card_insert_le _ _) (by simp)
end NUS
