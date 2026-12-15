-- Prove2me | solution 1 for LangtonsAnt.lin_split
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:34:53.124436+00:00
-- url     : https://prove2.me/submissions/15d126bb-5442-458b-b361-a31de856d689

import Definitions.hex_1a.hex_ed.Def_LangtonsAnt_KidsParam
import Theorems.hex_4d.hex_b4.Thm_LangtonsAnt_lin_upd_sub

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

theorem kd_nsmul_cell (n : Nat) (x v : Cell) :
    Cell.nsmul n (x + v) = Cell.nsmul n x + Cell.nsmul n v := by
  apply Cell.ext
  · show (n : Int) * (x.x + v.x) = (n : Int) * x.x + (n : Int) * v.x
    rw [Int.mul_add]
  · show (n : Int) * (x.y + v.y) = (n : Int) * x.y + (n : Int) * v.y
    rw [Int.mul_add]

theorem kd_zero_add (a : Cell) : (⟨0, 0⟩ : Cell) + a = a := by
  apply Cell.ext <;> simp

/-! ### Sums of the vectors of a box -/

theorem lin_congr {ν ν' : Nat → Nat} : ∀ (vs : List Cell) (i : Nat),
    (∀ k, i ≤ k → k < i + vs.length → ν k = ν' k) → lin ν i vs = lin ν' i vs
  | [], _, _ => rfl
  | v :: vs, i, h => by
    show Cell.nsmul (ν i) v + lin ν (i + 1) vs = Cell.nsmul (ν' i) v + lin ν' (i + 1) vs
    rw [h i (Nat.le_refl i) (by rw [List.length_cons]; omega),
      lin_congr vs (i + 1) (fun k h1 h2 => h k (by omega) (by rw [List.length_cons]; omega))]

theorem lin_append_one (ν : Nat → Nat) (u : Cell) : ∀ (vs : List Cell) (i : Nat),
    lin ν i (vs ++ [u]) = lin ν i vs + Cell.nsmul (ν (i + vs.length)) u
  | [], i => by
    show Cell.nsmul (ν i) u + ⟨0, 0⟩ = ⟨0, 0⟩ + Cell.nsmul (ν (i + 0)) u
    rw [Nat.add_zero, kd_add_zero, kd_zero_add]
  | v :: vs, i => by
    show Cell.nsmul (ν i) v + lin ν (i + 1) (vs ++ [u])
      = Cell.nsmul (ν i) v + lin ν (i + 1) vs + Cell.nsmul (ν (i + (vs.length + 1))) u
    have e : i + 1 + vs.length = i + (vs.length + 1) := by omega
    rw [lin_append_one ν u vs (i + 1), e]
    apply Cell.ext <;> simp only [Cell.add_x, Cell.add_y] <;> omega

/-! ### The stretches that move a cell, as vectors of parameters -/

/-! ### Entries -/

end LangtonsAnt

open LangtonsAnt in
theorem solution (ν : Nat → Nat) (ns i j : Nat) (hj : j ≤ ν i) (V : List Cell)
    (hV : V.length = ns) (u : Cell) :
    lin (upd (upd ν i (ν i - j)) ns j) 0 (V ++ [u + vecOf 0 V i]) = lin ν 0 V + Cell.nsmul j u := by
  have h1 : lin (upd (upd ν i (ν i - j)) ns j) 0 V = lin (upd ν i (ν i - j)) 0 V :=
    lin_congr V 0 (fun k _ hk => by
      show (if k = ns then j else upd ν i (ν i - j) k) = upd ν i (ν i - j) k
      rw [if_neg (by omega)])
  have h2 : upd (upd ν i (ν i - j)) ns j (0 + V.length) = j := by
    rw [Nat.zero_add, hV]
    exact upd_at _ ns j
  have h3 := lin_upd_sub ν i j hj V 0
  rw [lin_append_one, h1, h2, kd_nsmul_cell]
  have hx := congrArg Cell.x h3
  have hy := congrArg Cell.y h3
  simp only [Cell.add_x, Cell.add_y] at hx hy
  apply Cell.ext <;> simp only [Cell.add_x, Cell.add_y] <;> omega
