-- Prove2me | solution 1 for RamanujanNested.truncRadicalNS_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T06:57:33.994465+00:00
-- url     : https://prove2.me/submissions/cb473d93-42c0-408b-89ad-74eb62c7f599

module
public import Mathlib
public import Definitions.hex_91.hex_80.Def_RamanujanNested_IdentityChainNthRoot
public import Theorems.hex_34.hex_66.Thm_RamanujanNested_rollUpNS_altCoeffR_bounded

set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Finset
namespace RamanujanNested
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) {N : ℝ} (hN : 2 ≤ N) (d : ℕ) :
    1 ≤ truncRadicalNS n N d ∧ truncRadicalNS n N d ≤ N :=
  rollUpNS_altCoeffR_bounded hn d N 1 hN (le_refl 1) (by linarith)
end RamanujanNested
