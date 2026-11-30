-- Prove2me | solution 1 for NUS.mem_covSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:50:18.93823+00:00
-- url     : https://prove2.me/submissions/19393536-d499-4cde-9337-c2b1617bc1be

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
theorem _root_.solution {R : Finset (Configuration V)} {v u : V} :
    u ∈ covSet R v ↔ ∃ c ∈ R, v ∈ c.τ ∧ c.j = u := by
  unfold covSet
  simp [Finset.mem_image, Finset.mem_filter, and_assoc]
end NUS
