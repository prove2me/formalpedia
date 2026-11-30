-- Prove2me | solution 1 for RamanujanNested.limitValNS_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T06:58:43.812226+00:00
-- url     : https://prove2.me/submissions/8bd5e9ec-e518-46ac-af15-8c1811165f3c

module
public import Mathlib
public import Definitions.hex_91.hex_80.Def_RamanujanNested_IdentityChainNthRoot
public import Theorems.hex_31.hex_5b.Thm_RamanujanNested_truncRadicalNS_bounded

set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Finset
open Filter Topology
namespace RamanujanNested
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) {N : ℝ} (hN : 2 ≤ N) : limitValNS n N ≤ N := by
  apply ciSup_le; intro d; exact (truncRadicalNS_bounded hn hN d).2
end RamanujanNested
