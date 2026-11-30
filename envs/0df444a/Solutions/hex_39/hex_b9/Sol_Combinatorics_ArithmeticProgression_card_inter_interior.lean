-- Prove2me | solution 1 for Combinatorics.ArithmeticProgression.card_inter_interior
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:08:03.98146+00:00
-- url     : https://prove2.me/submissions/b0807933-c464-4ab2-b74a-b89dcdf04fec

module
public import Definitions.hex_f2.hex_65.Def_DensityHalesJewett_Szemeredi
public import Definitions.hex_c0.hex_3f.Def_DensityHalesJewett_Varnavides

set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics Combinatorics.ArithmeticProgression
namespace Combinatorics.ArithmeticProgression
theorem _root_.solution (n W : ℕ) (A : Finset ℕ) (hAn : A ⊆ range n) :
    #A ≤ #(A ∩ Icc W (n - W)) + 2 * W := by
  have houtside :
      A \ Icc W (n - W) ⊆ range W ∪ Ico (n - W) n := by
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_Icc] at hx
    rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    have := Finset.mem_range.mp (hAn hx.1)
    omega
  have : #(A \ Icc W (n - W)) ≤ 2 * W := by
    apply (Finset.card_le_card houtside).trans
    apply (Finset.card_union_le _ _).trans
    rw [Finset.card_range, Nat.card_Ico]
    omega
  rw [← Finset.card_inter_add_card_sdiff A (Icc W (n - W))]
  omega
end Combinatorics.ArithmeticProgression
