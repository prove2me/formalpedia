-- Prove2me | solution 1 for LangtonsAnt.cover1a_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:36:45.867339+00:00
-- url     : https://prove2.me/submissions/2784c974-d0ff-4db8-b027-d3c1ee5d4ffa

import Definitions.hex_be.hex_f1.Def_LangtonsAnt_CoverFamilies
import Theorems.hex_3e.hex_0d.Thm_LangtonsAnt_check1_sound
import Theorems.hex_49.hex_64.Thm_LangtonsAnt_moveCell_eq_mv
import Theorems.hex_03.hex_14.Thm_LangtonsAnt_mv_add
import Theorems.hex_1d.hex_6b.Thm_LangtonsAnt_single_sound

/-
Single states and families of states with two black cells
(`proofs/langtons_ant/two_black_cells.md`, Sections 6.2 and 6.3).

* `findHighway` runs a state block after block until a certificate of the Highway Lemma
  appears, and returns the first block at which it holds. `findSparse` does the same with
  fewer tests; `single cells = true` implies that the state with these black cells reaches the
  highway (`single_sound`). No certificate from outside is needed.
* A `Fam` is a family of states with two black cells and two parameters `a, b ≥ 0`: each cell is
  moved by `a` periods of a first drift and by `b` periods of a second drift, or not, as four
  flags say. These are the families of Section 6.2.
* `cover1a`, `cover1b`, `cover2` cover a family as in Section 6.3: a base point at the distance
  `δ` above the lower bounds is settled by the checker of `Checker.lean` (`check1`, `check2`),
  which gives all points at or above the base point; the slabs below it are families with one
  parameter less, and a family without parameters is a single state. The numbers `δ` and the
  guards are read from a list of integers, which comes from outside and is not trusted:
  whatever the list is, if the function returns a value, every member of the family reaches
  the highway (`cover1a_sound`, `cover1b_sound`, `cover2_sound`, `coverList_sound`).
-/

namespace LangtonsAnt

/-! ### Lists -/

/-! ### Single states -/

/-! ### Moving a cell -/

theorem mv_zero (f : Bool) (d : Drift) (z : Cell) : mv f 0 d z = z := by
  cases f
  · rfl
  · exact Cell.add_nsmul_zero _ _

theorem mv_comm (f g : Bool) (n m : Nat) (d e : Drift) (z : Cell) :
    mv f n d (mv g m e z) = mv g m e (mv f n d z) := by
  cases f <;> cases g
  · rfl
  · rfl
  · rfl
  · exact Cell.add_right_comm _ _ _

/-! ### Families -/

theorem Fam.c1_add (F : Fam) (a b n1 n2 : Nat) :
    F.c1 (a + n1) (b + n2) = mv F.m11 n1 F.d1 (mv F.m12 n2 F.d2 (F.c1 a b)) := by
  show mv F.m12 (b + n2) F.d2 (mv F.m11 (a + n1) F.d1 F.z1)
      = mv F.m11 n1 F.d1 (mv F.m12 n2 F.d2 (mv F.m12 b F.d2 (mv F.m11 a F.d1 F.z1)))
  rw [mv_add, mv_add, mv_comm F.m11 F.m12 n1 n2, mv_comm F.m11 F.m12 n1 b]

theorem Fam.c2_add (F : Fam) (a b n1 n2 : Nat) :
    F.c2 (a + n1) (b + n2) = mv F.m21 n1 F.d1 (mv F.m22 n2 F.d2 (F.c2 a b)) := by
  show mv F.m22 (b + n2) F.d2 (mv F.m21 (a + n1) F.d1 F.z2)
      = mv F.m21 n1 F.d1 (mv F.m22 n2 F.d2 (mv F.m22 b F.d2 (mv F.m21 a F.d1 F.z2)))
  rw [mv_add, mv_add, mv_comm F.m21 F.m22 n1 n2, mv_comm F.m21 F.m22 n1 b]

/-! ### Reading a guard -/

/-! ### Covering a family -/

theorem flagsOK_sound {d : Drift} {lo : Int} {c1 : Cell} {f1 : Bool} {c2 : Cell} {f2 : Bool}
    (h : flagsOK d lo c1 f1 c2 f2 = true) :
    f1 = decide (lo + 4 ≤ d.lev c1) ∧ f2 = decide (lo + 4 ≤ d.lev c2) := by
  unfold flagsOK at h
  rw [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩

/-! ### A list of families -/

end LangtonsAnt

open LangtonsAnt in
theorem solution {F : Fam} {la b : Nat} {toks rest : List Int}
    (h : cover1a F la b toks = some rest) : ∀ a, la ≤ a → Good (F.at a b) := by
  cases toks with
  | nil => simp [cover1a] at h
  | cons delta toks =>
    unfold cover1a at h
    dsimp only at h
    cases hg : readGuard 1 toks with
    | none => rw [hg] at h; exact absurd h (by simp)
    | some g =>
      obtain ⟨final, w, evs, rest'⟩ := g
      rw [hg] at h
      dsimp only at h
      by_cases ht : (decide (0 ≤ delta) && flagsOK F.d1 (loOf F.d1 (F.c1 (la + delta.toNat) b) F.m11 (F.c2 (la + delta.toNat) b) F.m21)
            (F.c1 (la + delta.toNat) b) F.m11 (F.c2 (la + delta.toNat) b) F.m21 &&
          check1 F.d1 (loOf F.d1 (F.c1 (la + delta.toNat) b) F.m11 (F.c2 (la + delta.toNat) b) F.m21)
            (F.at (la + delta.toNat) b) w final evs &&
          (List.range delta.toNat).all (fun i => single (F.at (la + i) b))) = true
      · simp only [Bool.and_eq_true] at ht
        obtain ⟨⟨⟨_, h1⟩, h2⟩, h3⟩ := ht
        obtain ⟨f1, f2⟩ := flagsOK_sound h1
        intro a ha
        by_cases hlt : a < la + delta.toNat
        · have := List.all_eq_true.mp h3 (a - la) (List.mem_range.mpr (by omega))
          have e : la + (a - la) = a := by omega
          rw [e] at this
          exact single_sound this
        · have key := check1_sound h2 (a - (la + delta.toNat))
          refine ⟨w, ?_⟩
          have e : a = la + delta.toNat + (a - (la + delta.toNat)) := by omega
          have e1 : F.c1 a b = mv F.m11 (a - (la + delta.toNat)) F.d1 (F.c1 (la + delta.toNat) b) := by
            have := F.c1_add (la + delta.toNat) b (a - (la + delta.toNat)) 0
            rw [mv_zero, Nat.add_zero, ← e] at this
            exact this
          have e2 : F.c2 a b = mv F.m21 (a - (la + delta.toNat)) F.d1 (F.c2 (la + delta.toNat) b) := by
            have := F.c2_add (la + delta.toNat) b (a - (la + delta.toNat)) 0
            rw [mv_zero, Nat.add_zero, ← e] at this
            exact this
          have em : member1 F.d1 (loOf F.d1 (F.c1 (la + delta.toNat) b) F.m11 (F.c2 (la + delta.toNat) b) F.m21 + 4)
              (F.at (la + delta.toNat) b) (a - (la + delta.toNat)) = ofCells (F.at a b) := by
            show ofCells [moveCell F.d1.lvl _ _ (F.c1 (la + delta.toNat) b),
              moveCell F.d1.lvl _ _ (F.c2 (la + delta.toNat) b)] = ofCells [F.c1 a b, F.c2 a b]
            rw [moveCell_eq_mv F.d1 _ _ _ F.m11 f1, moveCell_eq_mv F.d1 _ _ _ F.m21 f2, ← e1, ← e2]
          rw [em] at key
          exact key
      · rw [if_neg ht] at h
        exact absurd h (by simp)
