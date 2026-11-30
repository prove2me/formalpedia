-- Prove2me | solution 1 for RamanujanNested.rollUpNS_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T06:53:38.650739+00:00
-- url     : https://prove2.me/submissions/31ff5f5c-289a-4104-8e5c-9fcb84f0700a

module
public import Mathlib
public import Definitions.hex_91.hex_80.Def_RamanujanNested_IdentityChainNthRoot

set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Finset
namespace RamanujanNested
theorem _root_.solution (n : ℕ) (a : ℕ → ℝ) (T : ℝ) (k : ℕ) :
    rollUpNS n a T (k + 1) =
      ((-1 : ℝ) ^ n + a 1 * rollUpNS n (fun j => a (j + 1)) T k) ^ (1 / (n : ℝ)) := rfl
end RamanujanNested
