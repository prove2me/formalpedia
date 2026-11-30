-- Prove2me | solution 1 for RamanujanNested.limitValNS_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:02:58.581245+00:00
-- url     : https://prove2.me/submissions/7b032f07-4c96-496f-bb7d-d2a9e5078408

module
public import Mathlib
public import Definitions.hex_91.hex_80.Def_RamanujanNested_IdentityChainNthRoot
public import Theorems.hex_31.hex_5b.Thm_RamanujanNested_truncRadicalNS_bounded
public import Theorems.hex_65.hex_77.Thm_RamanujanNested_truncRadicalNS_monotone

set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Finset
open Filter Topology
namespace RamanujanNested
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) {N : ℝ} (hN : 2 ≤ N) :
    Tendsto (truncRadicalNS n N) atTop (𝓝 (limitValNS n N)) := by
  have hmono := truncRadicalNS_monotone hn hN
  have hbdd : BddAbove (Set.range (truncRadicalNS n N)) := by
    refine ⟨N, ?_⟩; rintro x ⟨d, rfl⟩; exact (truncRadicalNS_bounded hn hN d).2
  exact tendsto_atTop_ciSup hmono hbdd
end RamanujanNested
