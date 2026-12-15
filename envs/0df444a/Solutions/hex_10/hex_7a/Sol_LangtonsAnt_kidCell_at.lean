-- Prove2me | solution 1 for LangtonsAnt.kidCell_at
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:35:23.840636+00:00
-- url     : https://prove2.me/submissions/328cd26d-8923-4158-b500-4cb3a47d35fd

import Definitions.hex_1a.hex_ed.Def_LangtonsAnt_KidsParam
import Theorems.hex_82.hex_2b.Thm_LangtonsAnt_addAt_length
import Theorems.hex_d4.hex_9b.Thm_LangtonsAnt_lin_addAt
import Theorems.hex_e8.hex_f4.Thm_LangtonsAnt_lin_replicate
import Theorems.hex_04.hex_f1.Thm_LangtonsAnt_lin_split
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

theorem entryVecs_length (ns : Nat) (e : Entry) : (entryVecs ns e).length = ns := by
  show (moverVecs e.outer (moverVecs e.inner (List.replicate ns ⟨0, 0⟩))).length = ns
  rw [moverVecs_length, moverVecs_length, List.length_replicate]

theorem entry_at {ns : Nat} {e : Entry} (h : e.idsOk ns = true) (ν : Nat → Nat) (j : Nat) :
    e.at ν j = e.cell + lin ν 0 (entryVecs ns e) + Cell.nsmul j e.dir.vec := by
  unfold Entry.idsOk at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  have h1 : ∀ x, x ∈ e.inner → x.1 < (List.replicate ns (⟨0, 0⟩ : Cell)).length := fun x hx => by
    rw [List.length_replicate]; exact idsBelow_lt h.1.1 x hx
  have h2 : ∀ x, x ∈ e.outer → x.1 < (moverVecs e.inner (List.replicate ns (⟨0, 0⟩ : Cell))).length :=
    fun x hx => by
      rw [moverVecs_length, List.length_replicate]; exact idsBelow_lt h.1.2 x hx
  show shiftBy ν e.outer (shiftBy ν e.inner e.cell + Cell.nsmul j e.dir.vec)
    = e.cell + lin ν 0 (moverVecs e.outer (moverVecs e.inner (List.replicate ns ⟨0, 0⟩)))
      + Cell.nsmul j e.dir.vec
  rw [shiftBy_tot, shiftBy_tot, lin_moverVecs ν e.outer _ h2, lin_moverVecs ν e.inner _ h1, lin_replicate]
  apply Cell.ext <;> simp only [Cell.add_x, Cell.add_y] <;> omega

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
    (hj : e.range.ok ν j) : bcellAt (kidNu ns e ν j) (kidCell ns e) = e.at ν j := by
  rw [entry_at h ν j]
  have hlen := entryVecs_length ns e
  unfold Entry.idsOk at h
  rw [Bool.and_eq_true] at h
  have hr := h.2
  unfold kidNu kidCell
  cases hrange : e.range with
  | point =>
    rw [hrange] at hj
    have ej : j = 0 := hj
    show e.cell + lin ν 0 (entryVecs ns e ++ [⟨0, 0⟩]) = e.cell + lin ν 0 (entryVecs ns e) + Cell.nsmul j e.dir.vec
    rw [lin_append_one, kd_nsmul_zero, ej, kd_zero_nsmul]
    apply Cell.ext <;> simp only [Cell.add_x, Cell.add_y] <;> omega
  | all =>
    show e.cell + lin (upd ν ns j) 0 (entryVecs ns e ++ [e.dir.vec])
      = e.cell + lin ν 0 (entryVecs ns e) + Cell.nsmul j e.dir.vec
    rw [lin_more ν ns j _ hlen]
    apply Cell.ext <;> simp only [Cell.add_x, Cell.add_y] <;> omega
  | below i =>
    rw [hrange] at hj hr
    have hi : i < ns := of_decide_eq_true hr
    have hj' : j < ν i := hj
    show e.cell + lin (upd (upd ν i (ν i - j)) ns j) 0 (entryVecs ns e ++ [e.dir.vec + vecOf 0 (entryVecs ns e) i])
      = e.cell + lin ν 0 (entryVecs ns e) + Cell.nsmul j e.dir.vec
    rw [lin_split ν ns i j (by omega) _ hlen]
    apply Cell.ext <;> simp only [Cell.add_x, Cell.add_y] <;> omega
  | upto i =>
    rw [hrange] at hj hr
    have hi : i < ns := of_decide_eq_true hr
    have hj' : 1 ≤ j ∧ j ≤ ν i := hj
    show e.cell + lin (upd (upd ν i (ν i - j)) ns j) 0 (entryVecs ns e ++ [e.dir.vec + vecOf 0 (entryVecs ns e) i])
      = e.cell + lin ν 0 (entryVecs ns e) + Cell.nsmul j e.dir.vec
    rw [lin_split ν ns i j hj'.2 _ hlen]
    apply Cell.ext <;> simp only [Cell.add_x, Cell.add_y] <;> omega
