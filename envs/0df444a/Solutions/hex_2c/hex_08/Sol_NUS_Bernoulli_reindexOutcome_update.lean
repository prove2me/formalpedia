-- Prove2me | solution 1 for NUS.Bernoulli.reindexOutcome_update
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:21:17.417835+00:00
-- url     : https://prove2.me/submissions/b158bcfa-7b11-4a79-bd69-2882ca926c55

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
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace NUS.Bernoulli
theorem _root_.solution {a b : Type*} [DecidableEq a] [DecidableEq b]
    (e : a ≃ b) (w : b → Bool) (t : a) :
    reindexOutcome e (Function.update w (e t) false) =
      Function.update (reindexOutcome e w) t false := by
  funext u
  by_cases h : u = t
  · subst u
    simp [reindexOutcome]
  · have he : e u ≠ e t := fun h' => h (e.injective h')
    simp [reindexOutcome, Function.update, h, he]
end NUS.Bernoulli
