-- Prove2me | solution 1 for PaperI.Split.deficit_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:56:21.394558+00:00
-- url     : https://prove2.me/submissions/4beffda4-c2a7-46e5-8b2e-7b2884ceee22

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement

set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι
open PaperI.Split
variable (G : Split)
namespace PaperI.Split
theorem _root_.solution :
    (∑ e : CliqueEdge G, min (kappa G e) 1) - (∑ e ∈ Hi G, (1 - kappa G e))
      = ∑ e : CliqueEdge G, kappa G e := by
  have hsplit_min := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun e => 1 ≤ kappa G e) (fun e => min (kappa G e) 1)
  have hsplit_k := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun e => 1 ≤ kappa G e) (fun e => kappa G e)
  have hHi : ∑ e ∈ Finset.univ.filter (fun e => 1 ≤ kappa G e), min (kappa G e) 1
      = ∑ e ∈ Finset.univ.filter (fun e => 1 ≤ kappa G e), (1 : ℝ) := by
    apply Finset.sum_congr rfl
    intro e he
    rw [Finset.mem_filter] at he
    exact min_eq_right he.2
  have hOff : ∑ e ∈ Finset.univ.filter (fun e => ¬ 1 ≤ kappa G e), min (kappa G e) 1
      = ∑ e ∈ Finset.univ.filter (fun e => ¬ 1 ≤ kappa G e), kappa G e := by
    apply Finset.sum_congr rfl
    intro e he
    rw [Finset.mem_filter] at he
    exact min_eq_left (le_of_lt (not_le.mp he.2))
  rw [hHi, hOff] at hsplit_min
  unfold Hi
  rw [Finset.sum_sub_distrib]
  linarith [hsplit_min, hsplit_k]
end PaperI.Split
