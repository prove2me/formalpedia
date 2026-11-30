-- Prove2me | solution 1 for NUS.Bernoulli.optionOutcome_some
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:02:47.816633+00:00
-- url     : https://prove2.me/submissions/430106d6-a6ba-4a23-b807-526866e1a91d

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut

set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace NUS.Bernoulli
theorem _root_.solution {i : Type*} (b : Bool) (a : i → Bool) (t : i) :
    optionOutcome b a (some t) = a t := rfl
end NUS.Bernoulli
