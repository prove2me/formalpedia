-- Prove2me | solution 1 for LangtonsAnt.parCell_at
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:35:24.484806+00:00
-- url     : https://prove2.me/submissions/6e772d42-cdea-4df9-812f-d9b56ea2b5ea

import Definitions.hex_1a.hex_ed.Def_LangtonsAnt_KidsParam
import Theorems.hex_04.hex_f1.Thm_LangtonsAnt_lin_split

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

/-- The sum for the parameters with one more parameter, which moves by `u`. -/
theorem lin_more (ν : Nat → Nat) (ns j : Nat) (V : List Cell) (hV : V.length = ns) (u : Cell) :
    lin (upd ν ns j) 0 (V ++ [u]) = lin ν 0 V + Cell.nsmul j u := by
  have h1 : lin (upd ν ns j) 0 V = lin ν 0 V :=
    lin_congr V 0 (fun k _ hk => by
      show (if k = ns then j else ν k) = ν k
      rw [if_neg (by omega)])
  have h2 : upd ν ns j (0 + V.length) = j := by
    rw [Nat.zero_add, hV]
    exact upd_at _ ns j
  rw [lin_append_one, h1, h2]

end LangtonsAnt

open LangtonsAnt in
theorem solution {ns : Nat} {e : Entry} (h : e.idsOk ns = true) (ν : Nat → Nat) (j : Nat)
    (hj : e.range.ok ν j) (c : BCell) (hc : c.2.length = ns) :
    bcellAt (kidNu ns e ν j) (parCell e.split c) = bcellAt ν c := by
  unfold Entry.idsOk at h
  rw [Bool.and_eq_true] at h
  have hr := h.2
  unfold kidNu Entry.split parCell
  cases hrange : e.range with
  | point =>
    show c.1 + lin ν 0 (c.2 ++ [⟨0, 0⟩]) = c.1 + lin ν 0 c.2
    rw [lin_append_one, kd_nsmul_zero, kd_add_zero]
  | all =>
    show c.1 + lin (upd ν ns j) 0 (c.2 ++ [⟨0, 0⟩]) = c.1 + lin ν 0 c.2
    rw [lin_more ν ns j _ hc, kd_nsmul_zero, kd_add_zero]
  | below i =>
    rw [hrange] at hj hr
    have hi : i < ns := of_decide_eq_true hr
    have hj' : j < ν i := hj
    have key := lin_split ν ns i j (by omega) c.2 hc ⟨0, 0⟩
    rw [kd_zero_add, kd_nsmul_zero, kd_add_zero] at key
    show c.1 + lin (upd (upd ν i (ν i - j)) ns j) 0 (c.2 ++ [vecOf 0 c.2 i]) = c.1 + lin ν 0 c.2
    rw [key]
  | upto i =>
    rw [hrange] at hj hr
    have hi : i < ns := of_decide_eq_true hr
    have hj' : 1 ≤ j ∧ j ≤ ν i := hj
    have key := lin_split ν ns i j hj'.2 c.2 hc ⟨0, 0⟩
    rw [kd_zero_add, kd_nsmul_zero, kd_add_zero] at key
    show c.1 + lin (upd (upd ν i (ν i - j)) ns j) 0 (c.2 ++ [vecOf 0 c.2 i]) = c.1 + lin ν 0 c.2
    rw [key]
