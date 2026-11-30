-- Prove2me | solution 1 for Complex.ascPochhammer_eval_split_reflection
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:09:45.491877+00:00
-- url     : https://prove2.me/submissions/fcd183a7-8261-4020-b7d9-dc31e24b814b

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Theorems.hex_3d.hex_ff.Thm_ascPochhammer_eval_split_reflect


set_option autoImplicit true
@[expose] public section
open Finset Polynomial
public section
noncomputable section
open Complex
namespace Complex
theorem _root_.solution (c : ℂ) {m n : ℕ} (hmn : m ≤ n) :
    (ascPochhammer ℂ n).eval c =
      (-1 : ℂ) ^ (n - m) * (ascPochhammer ℂ m).eval c *
        (ascPochhammer ℂ (n - m)).eval (1 - c - n) :=
  ascPochhammer_eval_split_reflect c hmn
end Complex
