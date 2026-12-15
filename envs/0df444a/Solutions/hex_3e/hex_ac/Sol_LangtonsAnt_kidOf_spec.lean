-- Prove2me | solution 1 for LangtonsAnt.kidOf_spec
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:35:54.280307+00:00
-- url     : https://prove2.me/submissions/18231bd2-8c75-43e4-a0bd-697a0cea2bb4

import Definitions.hex_86.hex_06.Def_LangtonsAnt_Kids
import Theorems.hex_60.hex_12.Thm_LangtonsAnt_boxSub_at
import Theorems.hex_10.hex_7a.Thm_LangtonsAnt_kidCell_at
import Theorems.hex_0b.hex_c2.Thm_LangtonsAnt_parCell_at
import Theorems.hex_26.hex_5a.Thm_LangtonsAnt_shiftBy_tot
import Theorems.hex_3e.hex_cd.Thm_LangtonsAnt_upd_upd

/-
The states with one more cell behind a family with a guard.

A box that is the family of a line (`leafFits` of `CoverBox.lean`) is a leaf of a covering. If the
covering is to go one cell deeper, the leaf needs its *kids*: boxes that contain every state that
arises from a member of the family by one more contact. `leafKids` computes them:

* the cells of the line are matched with the cells of the box, whose first cell is the cell that
  was met last (`matchCells`);
* the time `tb` at which the ant of the base state first stands on that cell is found by a run,
  and `chainLists` gives the cells of the ant of every member before and after the corresponding
  time `T(ν)` of its own run;
* a test makes sure that the ant of no member stands on the last cell before the time `T(ν)`
  (`noMeet`, for every entry before that time), and that it does stand on it at that time (the
  stretches that move the cell are those of the start). So `T(ν)` is the time of the contact;
* every entry after that time gives a box with one more cell and one more parameter
  (`KidsParam.lean`). An entry of a step is left out if the same cell with the same stretches is
  an entry of a step before the contact: the ant of every member has been there. Of the entries
  of the final highway only the hindmost of every class are taken, and of their families the
  first members on which the ant has stood before the contact are left out.

`leafKids_sound`: if every kid is closed to the depth `r`, every member of the box whose ant
meets its first cell for the first time at some time is closed to the depth `r + 1`.
-/

namespace LangtonsAnt

/-! ### Sets of keys -/

theorem beforeSet_mem {steps : List Entry} {c : Cell} {inn : List (Nat × SDrift)}
    (h : (beforeSet steps).contains (c, inn) = true) :
    ∃ e, e ∈ steps ∧ e.outer = [] ∧ e.cell = c ∧ e.inner = inn := by
  unfold beforeSet at h
  rw [Std.HashSet.contains_ofList] at h
  obtain ⟨e, he, eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp h)
  rw [List.mem_filter] at he
  exact ⟨e, he.1, List.isEmpty_iff.mp he.2, congrArg Prod.fst eq, congrArg Prod.snd eq⟩

/-- A cell of a step, and the member `j` of an entry with the same stretches. -/
theorem step_at_eq (ν : Nat → Nat) {e e' : Entry} {j : Nat}
    (h1 : e'.cell = e.cell + Cell.nsmul j e.dir.vec) (h2 : e'.inner = e.inner)
    (ho : e.outer = []) (ho' : e'.outer = []) : e'.at ν 0 = e.at ν j := by
  show shiftBy ν e'.outer (shiftBy ν e'.inner e'.cell + Cell.nsmul 0 e'.dir.vec)
    = shiftBy ν e.outer (shiftBy ν e.inner e.cell + Cell.nsmul j e.dir.vec)
  rw [ho, ho', h1, h2, kd_zero_nsmul]
  show shiftBy ν e.inner (e.cell + Cell.nsmul j e.dir.vec) + ⟨0, 0⟩
    = shiftBy ν e.inner e.cell + Cell.nsmul j e.dir.vec
  rw [shiftBy_tot, shiftBy_tot, kd_add_zero]
  apply Cell.ext <;> simp only [Cell.add_x, Cell.add_y] <;> omega

/-! ### The kids of an entry -/

theorem lead_spec (before : Seen) (e : Entry) : ∀ (fuel k : Nat),
    (∀ j, j < k → before.contains (e.cell + Cell.nsmul j e.dir.vec, e.inner) = true) →
    ∀ j, j < lead before e fuel k → before.contains (e.cell + Cell.nsmul j e.dir.vec, e.inner) = true
  | 0, _, h, j, hj => h j hj
  | fuel + 1, k, h, j, hj => by
    unfold lead at hj
    by_cases hc : before.contains (e.cell + Cell.nsmul k e.dir.vec, e.inner) = true
    · rw [if_pos hc] at hj
      refine lead_spec before e fuel (k + 1) (fun j' hj' => ?_) j hj
      by_cases e' : j' = k
      · rw [e']; exact hc
      · exact h j' (by omega)
    · rw [if_neg hc] at hj
      exact h j hj

/-- The box of an entry has the member with the cell of the entry. -/
theorem kid_box {ns : Nat} {par : Box} {e : Entry} (hok : e.idsOk ns = true)
    (hpar : ∀ c, c ∈ par → c.2.length = ns) (ν : Nat → Nat) (j : Nat) (hj : e.range.ok ν j) :
    boxAt (kidCell ns e :: par.map (parCell e.split)) (kidNu ns e ν j) = e.at ν j :: boxAt par ν := by
  show bcellAt (kidNu ns e ν j) (kidCell ns e) :: (par.map (parCell e.split)).map (bcellAt (kidNu ns e ν j))
    = e.at ν j :: par.map (bcellAt ν)
  rw [kidCell_at hok ν j hj, List.map_map]
  congr 1
  exact List.map_congr_left (fun c hc => parCell_at hok ν j hj c (hpar c hc))

/-! ### The entries of the final highway -/

/-! ### The cells of the line and the cells of the box -/

/-! ### The kids of a leaf -/

end LangtonsAnt

open LangtonsAnt in
theorem solution {ns : Nat} {steps : List Entry} {par : Box} {e : Entry} (hok : e.idsOk ns = true)
    (hpar : ∀ c, c ∈ par → c.2.length = ns) (ν : Nat → Nat) (j : Nat) (hj : e.range.ok ν j) :
    (∃ e', e' ∈ steps ∧ e'.at ν 0 = e.at ν j) ∨ (e.at ν j ∈ boxAt par ν) ∨
    ∃ K, kidOf ns (beforeSet steps) par e = some K ∧ ∃ ρ, boxAt K ρ = e.at ν j :: boxAt par ν := by
  have hbox := kid_box hok hpar ν j hj
  have hj0 := hj
  unfold kidOf
  cases hrange : e.range with
  | point =>
    rw [hrange] at hj
    have ej : j = 0 := hj
    dsimp only
    by_cases hc : ((e.outer.isEmpty && (beforeSet steps).contains (e.cell, e.inner)) ||
        (par.map (parCell e.split)).contains (kidCell ns e)) = true
    · rw [Bool.or_eq_true] at hc
      rcases hc with hc | hc
      · rw [Bool.and_eq_true] at hc
        obtain ⟨e', he', ho', h1, h2⟩ := beforeSet_mem hc.2
        left
        refine ⟨e', he', ?_⟩
        rw [ej]
        apply step_at_eq ν _ h2 (List.isEmpty_iff.mp hc.1) ho'
        rw [h1, kd_zero_nsmul, kd_add_zero]
      · right; left
        obtain ⟨c, hc', ec⟩ := List.mem_map.mp (List.contains_iff_mem.mp hc)
        have h3 := parCell_at hok ν j hj0 c (hpar c hc')
        rw [ec, kidCell_at hok ν j hj0] at h3
        rw [h3]
        exact List.mem_map.mpr ⟨c, hc', rfl⟩
    · right; right
      rw [if_neg hc]
      exact ⟨_, rfl, _, hbox⟩
  | below i =>
    right; right
    exact ⟨_, rfl, _, hbox⟩
  | upto i =>
    right; right
    exact ⟨_, rfl, _, hbox⟩
  | all =>
    dsimp only
    by_cases hlt : j < leadOf (beforeSet steps) e
    · left
      unfold leadOf at hlt
      by_cases ho : e.outer.isEmpty = true
      · rw [if_pos ho] at hlt
        have hc := lead_spec (beforeSet steps) e 64 0 (fun j' hj' => absurd hj' (Nat.not_lt_zero j')) j hlt
        obtain ⟨e', he', ho', h1, h2⟩ := beforeSet_mem hc
        exact ⟨e', he', step_at_eq ν h1 h2 (List.isEmpty_iff.mp ho) ho'⟩
      · rw [if_neg ho] at hlt
        exact absurd hlt (Nat.not_lt_zero j)
    · right; right
      refine ⟨_, rfl, upd (upd ν ns j) ns (j - leadOf (beforeSet steps) e), ?_⟩
      have enu : kidNu ns e ν j = upd ν ns j := by
        unfold kidNu
        rw [hrange]
      rw [boxSub_at, upd_at, upd_upd, upd_upd]
      have ej : leadOf (beforeSet steps) e + 1 * (j - leadOf (beforeSet steps) e) = j := by omega
      rw [ej, ← enu]
      exact hbox
