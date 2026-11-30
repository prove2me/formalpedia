-- Prove2me | solution 1 for NUS.mem_offSide
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:50:08.525642+00:00
-- url     : https://prove2.me/submissions/51ba3dbc-79ee-45c9-98c3-21acf61a00c7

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
omit [DecidableEq V]
namespace NUS
theorem _root_.solution {σ : V → Bool} {v : V} : v ∈ offSide σ ↔ σ v = false := by
  unfold offSide; simp
end NUS
