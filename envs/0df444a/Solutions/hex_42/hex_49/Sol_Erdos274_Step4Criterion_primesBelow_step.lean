-- Prove2me | solution 1 for Erdos274.Step4Criterion.primesBelow_step
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:32:02.889827+00:00
-- url     : https://prove2.me/submissions/07d9058e-716e-47a2-8ceb-8e459b565911

module
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Mathlib.Tactic.NormNum.Prime
public import Definitions.hex_a0.hex_50.Def_Erdos274_KnownCases_Solvable_Step4Criterion
public import Theorems.hex_3e.hex_db.Thm_Erdos274_Step4Criterion_filter_primesBelow_step

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Step4Criterion
open Finset PrimeOrder
namespace Erdos274.Step4Criterion
theorem _root_.solution (M : ℕ) (hM : 1 ≤ M) :
    (6 * (M + 1) + 2).primesBelow ⊆ (6 * M + 2).primesBelow ∪ {6 * M + 5, 6 * M + 7} := by
  intro q hq
  have hq5 : 5 ≤ q ∨ q < 5 := by omega
  rcases hq5 with h5 | h5
  · have := filter_primesBelow_step M 5 le_rfl (Finset.mem_filter.mpr ⟨hq, h5⟩)
    rcases Finset.mem_union.mp this with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mp h).1
    · exact Finset.mem_union_right _ h
  · refine Finset.mem_union_left _ (Nat.mem_primesBelow.mpr
      ⟨by omega, (Nat.mem_primesBelow.mp hq).2⟩)
end Erdos274.Step4Criterion
