-- Prove2me | solution 1 for NUS.Bernoulli.optionOutcome_none
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:36:08.802724+00:00
-- url     : https://prove2.me/submissions/1d375873-8b1d-4043-856f-158258a8380b

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut

set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace NUS.Bernoulli
theorem _root_.solution {i : Type*} (b : Bool) (a : i → Bool) :
    optionOutcome b a none = b := rfl
end NUS.Bernoulli
