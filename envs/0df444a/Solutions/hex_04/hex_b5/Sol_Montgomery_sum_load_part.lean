-- Prove2me | solution 1 for Montgomery.sum_load_part
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:26:14.19517+00:00
-- url     : https://prove2.me/submissions/5874a08a-8181-4a3e-b2a9-70fd444799b5

module
public import Mathlib
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
public import Theorems.hex_9a.hex_3c.Thm_Montgomery_card_filter_part_eq_one

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution (hG : IsPartite G part) (ψ : Finset V → ℝ) (p : V) (i : Fin r)
    (hi : i ≠ part p) :
    ∑ q ∈ P part i, load r G ψ p q = vload r G ψ p := by
  unfold load vload
  rw [sum_comm' (t' := (G.cliqueFinset r).filter (p ∈ ·))
    (s' := fun K => K.filter fun q => part q = i)]
  · apply sum_congr rfl
    intro K hK
    rw [sum_const, card_filter_part_eq_one hG (mem_filter.1 hK).1 i, one_smul]
  · intro q K
    simp only [P, mem_filter, mem_univ, true_and]
    tauto
end Montgomery
