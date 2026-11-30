-- Prove2me | solution 1 for Domain.Recursive.primrec_crossInner
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:38:58.814863+00:00
-- url     : https://prove2.me/submissions/13f7939f-4257-4a0a-a816-2d2f0b2b7c3a

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Theorems.hex_d2.hex_80.Thm_Domain_Recursive_primrec_crossInnerStep
import Theorems.hex_ed.hex_53.Thm_Domain_Recursive_primrec_foldCode


set_option autoImplicit true
open Domain Domain.Recursive
namespace Domain.Recursive
theorem _root_.solution {bop : ℕ → ℕ} (hbop : Nat.Primrec bop) :
    Nat.Primrec (fun t => crossInner bop t.unpair.1 t.unpair.2) :=
  (primrec_foldCode (primrec_crossInnerStep hbop) Nat.Primrec.left (Nat.Primrec.const 0)
    Nat.Primrec.right).of_eq fun _ => rfl
end Domain.Recursive
