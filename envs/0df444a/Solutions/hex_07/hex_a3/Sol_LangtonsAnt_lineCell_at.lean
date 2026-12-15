-- Prove2me | solution 1 for LangtonsAnt.lineCell_at
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:33:32.078272+00:00
-- url     : https://prove2.me/submissions/a3fec828-96a6-4076-8736-9d55c357a923

import Definitions.hex_1a.hex_ed.Def_LangtonsAnt_KidsParam
import Theorems.hex_82.hex_2b.Thm_LangtonsAnt_addAt_length
import Theorems.hex_d4.hex_9b.Thm_LangtonsAnt_lin_addAt
import Theorems.hex_e8.hex_f4.Thm_LangtonsAnt_lin_replicate
import Theorems.hex_35.hex_93.Thm_LangtonsAnt_moveBy_eq
import Theorems.hex_26.hex_5a.Thm_LangtonsAnt_shiftBy_tot

/-
From the entries of a list of visited cells to cells of boxes.

An entry of `ListsMany.lean` stands for the cells `cell + Σ ν i · v i + j · dir`, where the sum runs
over the stretches that move the cell and `j` is restricted by the range of the entry. A box
(`CoverBox.lean`) has cells `c + Σ ρ k · V k` with free parameters `ρ k ≥ 0`. This file turns the
one into the other, for a family with `ns` stretches:

* the parameters `0, …, ns - 1` of the box are the numbers of periods of the stretches, and the
  parameter `ns` is the index `j` of the entry;
* for an entry of the block of a crossing of the stretch `i`, whose index is restricted by the
  number `ν i` of periods of that stretch, the parameter `i` of the box is `ν i - j`. This turns
  both ranges `0 ≤ j < ν i` and `1 ≤ j ≤ ν i` into free parameters (and admits `j = 0` and
  `j = ν i` in both cases, which does no harm). The other cells of the state depend on `ν i` as
  well, and are rewritten with `parCell`.

`kidCell_at` and `parCell_at` say that the cell of the entry and the other cells of the member
`ν` are the cells of the box for the parameters `kidNu`.
-/

namespace LangtonsAnt

/-! ### Cells -/

theorem kd_zero_add (a : Cell) : (⟨0, 0⟩ : Cell) + a = a := by
  apply Cell.ext <;> simp

/-! ### Sums of the vectors of a box -/

/-! ### The stretches that move a cell, as vectors of parameters -/

theorem moverVecs_length : ∀ (l : List (Nat × SDrift)) (base : List Cell),
    (moverVecs l base).length = base.length
  | [], _ => rfl
  | x :: l, base => by
    show (addAt x.2.vec x.1 (moverVecs l base)).length = base.length
    rw [addAt_length, moverVecs_length l base]

theorem lin_moverVecs (ν : Nat → Nat) : ∀ (l : List (Nat × SDrift)) (base : List Cell),
    (∀ x, x ∈ l → x.1 < base.length) → lin ν 0 (moverVecs l base) = lin ν 0 base + tot ν l
  | [], base, _ => (kd_add_zero _).symm
  | x :: l, base, h => by
    have hx : x.1 < (moverVecs l base).length := by
      rw [moverVecs_length]
      exact h x List.mem_cons_self
    show lin ν 0 (addAt x.2.vec x.1 (moverVecs l base)) = lin ν 0 base + (tot ν l + Cell.nsmul (ν x.1) x.2.vec)
    rw [lin_addAt ν x.2.vec x.1 (moverVecs l base) 0 hx, Nat.zero_add,
      lin_moverVecs ν l base (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    apply Cell.ext <;> simp only [Cell.add_x, Cell.add_y] <;> omega

theorem idsBelow_lt {ns : Nat} {l : List (Nat × SDrift)} (h : idsBelow ns l = true) :
    ∀ x, x ∈ l → x.1 < ns :=
  fun x hx => of_decide_eq_true (List.all_eq_true.mp h x hx)

/-! ### Entries -/

end LangtonsAnt

open LangtonsAnt in
theorem solution (ns : Nat) (cs : List Spec) (z : Cell) (h : idsBelow ns (movedOf cs z) = true)
    (ν : Nat → Nat) : bcellAt ν (lineCell ns cs z) = moveBy ν cs z := by
  show z + lin ν 0 (moverVecs (movedOf cs z) (List.replicate ns ⟨0, 0⟩)) = moveBy ν cs z
  rw [lin_moverVecs ν _ _ (fun x hx => by rw [List.length_replicate]; exact idsBelow_lt h x hx),
    lin_replicate, kd_zero_add, moveBy_eq, shiftBy_tot]
