-- Prove2me | solution 1 for SumsDifferences.NonShannon.pushWeight_pos_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:08:52.765503+00:00
-- url     : https://prove2.me/submissions/8bfe92c5-0b86-42b7-b071-db9ad1971db4

module
public import Mathlib
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_65.hex_18.Def_SumDifference_CopyLemma

set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
open SumsDifferences.NonShannon
variable {ι κ α β : Type*} [DecidableEq κ]
namespace SumsDifferences.NonShannon
theorem _root_.solution {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    {γ : Type*} [DecidableEq γ] (F : ι → γ) {i : ι} (hi : i ∈ s) (hpi : 0 < p i) :
    0 < pushWeight s p F (F i) := by
  unfold pushWeight
  have hmem : i ∈ s.filter (fun j => F j = F i) := by simp [hi]
  calc 0 < p i := hpi
    _ ≤ ∑ j ∈ s with F j = F i, p j :=
      Finset.single_le_sum (f := p) (fun j hj => hp j (Finset.mem_filter.mp hj).1) hmem
end SumsDifferences.NonShannon
