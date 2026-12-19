-- Prove2me | Definitions.hex_31.hex_95.Def_CVQC_Cryptography_9ae98a2153
-- name    : CVQC_Cryptography_9ae98a2153
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:48:17.684324+00:00
-- url     : https://prove2.me/theorems/3195e032-d3a8-58a5-a84c-e8d3fc657068
-- title:
--   Four Original Roster Key Replay
-- statement:
--   - **Four Original Roster Key Replay.** The live key book obtained by running each original local key replay exactly as far as the common roster clock has reached that job.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeFourOriginalRosterKeyReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourOriginalRosterKeyReplay.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourOriginalRosterKeyReplay.lean

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_8a.hex_15.Def_CVQC_QuantumCircuits_0cae396bcb



set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 2400000
set_option cleanup.letToHave false

namespace QSampVerif.Distillation

open CCZInjection
open scoped Classical

private abbrev Key (n : ℕ) := (Fin n → ZMod 2) × (Fin n → ZMod 2)
private abbrev L (d : ℕ) := (fourTreeNodeOrder d).length
private abbrev W {jobs : ℕ} (d : ℕ) (width : Fin jobs → ℕ) (k : ℕ) := 3*fourOriginalRosterWidth d width k

variable {jobs d : ℕ} (width : Fin jobs → ℕ) (pattern : ∀ j, Fin (width j) → Bool)

/-- The live key book obtained by running each original local key replay
exactly as far as the common roster clock has reached that job. -/
noncomputable def fourOriginalRosterReplayKeys (p : ∀ j, Fin (4^d) → Key (width j))
    (k : ℕ) : FourOriginalRosterKeys d width k :=
  fun j => (fourOriginalKeyTape (pattern j) (fourOriginalRosterProgress d k j) (Nat.min_le_left _ _)
    (fun i => p j i.val)).1

private theorem rosterReplayKeys_cast (p : ∀ j, Fin (4^d) → Key (width j)) (k : ℕ)
    (j : Fin jobs) (t : ℕ) (ht : t ≤ L d) (h : fourOriginalRosterProgress d k j = t) :
    cast (congrArg (FourOriginalTreeKeys d (width j)) h) (fourOriginalRosterReplayKeys width pattern p k j) =
      (fourOriginalKeyTape (pattern j) t ht (fun i => p j i.val)).1 := by
  subst t
  rfl

theorem fourOriginalRosterReplayKeys_zero (p : ∀ j, Fin (4^d) → Key (width j)) :
    fourOriginalRosterReplayKeys width pattern p 0 = fun j i => p j i.val := by
  funext j
  have h : fourOriginalRosterProgress d 0 j = 0 := by simp [fourOriginalRosterProgress]
  apply (Equiv.cast (congrArg (FourOriginalTreeKeys d (width j)) h)).injective
  change cast (congrArg (FourOriginalTreeKeys d (width j)) h) (fourOriginalRosterReplayKeys width pattern p 0 j) = _
  rw [rosterReplayKeys_cast width pattern p 0 j 0 (Nat.zero_le _) h]
  have hLeaf {a b : ℕ} (e : a = b) :
      cast (congrArg (FourOriginalTreeKeys d (width j)) e) (fun i => p j i.val) = fun i => p j i.val := by
    subst b
    rfl
  change (fun i => p j i.val) =
    cast (congrArg (FourOriginalTreeKeys d (width j)) h) (fun i => p j i.val)
  exact (hLeaf h).symm

/-- The chronological cut removes the independently indexed measured
key of the addressed original job and keeps the next live key book. -/
theorem fourOriginalRosterReplayKeys_cut (p : ∀ j, Fin (4^d) → Key (width j))
    (k : ℕ) (hk : k < jobs*L d) :
    let j := fourOriginalRosterJob hk
    let i : Fin (L d) := ⟨k%L d,fourOriginalRosterNodeRange hk⟩
    fourOriginalRosterKeyAtCut width pattern hk (fourOriginalRosterReplayKeys width pattern p k) =
      (fourOriginalRosterReplayKeys width pattern p (k+1),(fourOriginalRosterKeyEquiv d width pattern p).2 j i) := by
  intro j i
  let book := FourOriginalTreeKeys d (width j)
  let keys := fourOriginalRosterReplayKeys width pattern p k
  let result := fourOriginalRosterKeyAtCut width pattern hk keys
  have hActive := fourOriginalRosterKeyAtCut_active width pattern hk keys
  change (cast (congrArg book (fourOriginalRosterProgress_next hk)) (result.1 j) =
      (fourOriginalKeyAtCut (pattern j) i.val i.isLt
        (cast (congrArg book (fourOriginalRosterProgress_current hk)) (keys j))).1) ∧
    result.2 = (fourOriginalKeyAtCut (pattern j) i.val i.isLt
      (cast (congrArg book (fourOriginalRosterProgress_current hk)) (keys j))).2 at hActive
  rw [rosterReplayKeys_cast width pattern p k j i.val i.isLt.le (fourOriginalRosterProgress_current hk),
    fourOriginalKeyTape_cut] at hActive
  apply Prod.ext
  · funext a
    by_cases ha : a = j
    · subst a
      apply (Equiv.cast (congrArg book (fourOriginalRosterProgress_next hk))).injective
      change cast (congrArg book (fourOriginalRosterProgress_next hk)) (result.1 j) =
        cast (congrArg book (fourOriginalRosterProgress_next hk)) (fourOriginalRosterReplayKeys width pattern p (k+1) j)
      rw [rosterReplayKeys_cast width pattern p (k+1) j (i.val+1) i.isLt (fourOriginalRosterProgress_next hk)]
      exact hActive.1
    · change result.1 a = _
      rw [fourOriginalRosterKeyAtCut_away width pattern hk keys a ha]
      exact rosterReplayKeys_cast width pattern p k a (fourOriginalRosterProgress d (k+1) a) (Nat.min_le_left _ _)
        (fourOriginalRosterProgress_away hk a ha).symm
  · exact hActive.2

/-- At the end of the roster each job retains its own original root
pad, regardless of the varying widths of earlier and later jobs. -/
theorem fourOriginalRosterReplayKeys_terminal (p : ∀ j, Fin (4^d) → Key (width j)) :
    fourOriginalRosterReplayKeys width pattern p (jobs*L d) =
      fun j _ => (fourOriginalRosterKeyEquiv d width pattern p).1 j := by
  funext j
  let h := fourOriginalRosterProgress_end d j
  apply (Equiv.cast (congrArg (FourOriginalTreeKeys d (width j)) h)).injective
  change cast (congrArg (FourOriginalTreeKeys d (width j)) h)
      (fourOriginalRosterReplayKeys width pattern p (jobs*L d) j) =
    cast (congrArg (FourOriginalTreeKeys d (width j)) h)
      (fun _ => (fourOriginalRosterKeyEquiv d width pattern p).1 j)
  rw [rosterReplayKeys_cast width pattern p (jobs*L d) j (L d) le_rfl h]
  have hConst {a b : ℕ} (e : a = b) (x : Key (width j)) :
      cast (congrArg (FourOriginalTreeKeys d (width j)) e) (fun _ => x) = fun _ => x := by
    subst b
    rfl
  rw [hConst h ((fourOriginalRosterKeyEquiv d width pattern p).1 j)]
  exact funext (fourOriginalKeyTape_terminal (pattern j) (p j))

/-- Read the original job-indexed measured keys in physical clock order. -/
noncomputable def fourOriginalRosterMeasuredRow (pad : ∀ j, Fin (L d) → Key (3*width j))
    (k : ℕ) : Key (W d width k) :=
  if hk : k < jobs*L d then
    let hWidth : fourOriginalRosterWidth d width k = width (fourOriginalRosterJob hk) := by
      simp only [fourOriginalRosterWidth,dif_pos hk]
    cast (congrArg (fun n => Key (3*n)) hWidth.symm)
      (pad (fourOriginalRosterJob hk) ⟨k%L d,fourOriginalRosterNodeRange hk⟩)
  else 0

/-- Collect a contiguous chronological segment of the original measured
keys in the head-and-tail type used by physical replay. -/
noncomputable def fourOriginalRosterMeasuredTape (pad : ∀ j, Fin (L d) → Key (3*width j)) :
    (k h : ℕ) → FutureUseMasks (W d width) k h
  | _,0 => ()
  | k,h+1 => (fourOriginalRosterMeasuredRow width pad k,fourOriginalRosterMeasuredTape pad (k+1) h)

/-- The chronological measured tape and its dependent row table select
exactly the same pad at each absolute clock. -/
theorem fourOriginalRosterMeasuredTape_eq (pad : ∀ j, Fin (L d) → Key (3*width j))
    (k h : ℕ) :
    futureUseMasksEquiv (W d width) k h (fun i => fourOriginalRosterMeasuredRow width pad (k+i.val)) =
      fourOriginalRosterMeasuredTape width pad k h := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    rw [futureUseMasksEquiv,fourOriginalRosterMeasuredTape]
    change (fourOriginalRosterMeasuredRow width pad k,futureUseMasksEquiv (W d width) (k+1) h _) = _
    refine Prod.ext rfl ?_
    rw [← ih (k+1)]
    apply congrArg (futureUseMasksEquiv (W d width) (k+1) h)
    funext i
    let e : k+i.succ.val = k+1+i.val := by simp only [Fin.val_succ]; omega
    change cast (congrArg (fun n => Key (W d width n)) e) (fourOriginalRosterMeasuredRow width pad (k+i.succ.val)) =
      fourOriginalRosterMeasuredRow width pad (k+1+i.val)
    have hRow {a b : ℕ} (e : a = b) :
        cast (congrArg (fun j => Key (W d width j)) e) (fourOriginalRosterMeasuredRow width pad a) =
          fourOriginalRosterMeasuredRow width pad b := by
      subst b
      rfl
    exact hRow e

/-- The physical chronological table is an exact reindexing of all
independent measured keys grouped by their original preparation jobs. -/
noncomputable def fourOriginalRosterMeasuredEquiv :
    (∀ j, Fin (L d) → Key (3*width j)) ≃ FutureUseMasks (W d width) 0 (jobs*L d) :=
  let flat : Fin jobs × Fin (L d) ≃ Fin (jobs*L d) := finProdFinEquiv
  let group : (∀ j, Fin (L d) → Key (3*width j)) ≃
      (∀ t : Fin jobs × Fin (L d), Key (3*width t.1)) :=
    { toFun := fun p t => p t.1 t.2
      invFun := fun p j i => p (j,i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let align := Equiv.piCongrRight (fun i : Fin (jobs*L d) =>
    Equiv.cast (show Key (3*width (flat.symm i).1) = Key (W d width (0+i.val)) by
      change Key (3*width (flat.symm i).1) = Key (3*fourOriginalRosterWidth d width (0+i.val))
      rw [Nat.zero_add, fourOriginalRosterWidth,dif_pos i.isLt]
      rfl))
  (group.trans ((Equiv.piCongrLeft' (fun t : Fin jobs × Fin (L d) => Key (3*width t.1)) flat).trans align)).trans
    (futureUseMasksEquiv (W d width) 0 (jobs*L d))

theorem fourOriginalRosterMeasuredEquiv_apply (pad : ∀ j, Fin (L d) → Key (3*width j)) :
    fourOriginalRosterMeasuredEquiv width pad = fourOriginalRosterMeasuredTape width pad 0 (jobs*L d) := by
  rw [← fourOriginalRosterMeasuredTape_eq]
  unfold fourOriginalRosterMeasuredEquiv
  apply congrArg (futureUseMasksEquiv (W d width) 0 (jobs*L d))
  funext i
  have hRow {a b : ℕ} (e : a = b) :
      cast (congrArg (fun j => Key (W d width j)) e) (fourOriginalRosterMeasuredRow width pad a) =
        fourOriginalRosterMeasuredRow width pad b := by
    subst b
    rfl
  rw [← hRow (Nat.zero_add i.val).symm,fourOriginalRosterMeasuredRow,dif_pos i.isLt]
  simp only [Equiv.trans_apply,Equiv.piCongrRight_apply,Equiv.coe_fn_mk,cast_cast]
  rfl

/-- Averaging the original leaf pads factors into independent averages
over the kept roots and the spent chronological Four tape. -/
theorem fourOriginalRosterLeafPads_average {A : Type*} [AddCommMonoid A] [Module ℂ A]
    (f : (∀ j, Key (width j)) → FutureUseMasks (W d width) 0 (jobs*L d) → A) :
    let Leaves := ∀ j, Fin (4^d) → Key (width j)
    let Roots := ∀ j, Key (width j)
    let Tape := FutureUseMasks (W d width) 0 (jobs*L d)
    let book := fourOriginalRosterKeyEquiv d width pattern
    (Fintype.card Leaves : ℂ)⁻¹ • (∑ p : Leaves, f (book p).1 (fourOriginalRosterMeasuredEquiv width (book p).2)) =
      (Fintype.card Roots : ℂ)⁻¹ • (∑ root : Roots, (Fintype.card Tape : ℂ)⁻¹ • (∑ tape : Tape, f root tape)) := by
  intro Leaves Roots Tape book
  let E : Leaves ≃ Roots × Tape := book.trans ((Equiv.refl _).prodCongr (fourOriginalRosterMeasuredEquiv width))
  change (Fintype.card Leaves : ℂ)⁻¹ • (∑ p : Leaves, f (E p).1 (E p).2) = _
  rw [Equiv.sum_comp E (fun z => f z.1 z.2),Fintype.card_congr E,Fintype.card_prod,Nat.cast_mul,
    Fintype.sum_prod_type,mul_inv_rev,mul_comm,mul_smul,Finset.smul_sum (r := (Fintype.card Tape : ℂ)⁻¹)]

/-- Replaying the spent original Four keys backwards with the kept roots
recovers exactly the live key book at any earlier chronological cut. -/
theorem fourOriginalRosterKeySuffix_replay (p : ∀ j, Fin (4^d) → Key (width j))
    (k h : ℕ) (hk : k+h = jobs*L d) :
    let table := fourOriginalRosterKeyEquiv d width pattern p
    fourOriginalRosterKeySuffix pattern (fun _ j _ => table.1 j) k h
      (fourOriginalRosterMeasuredTape width table.2 k h) = fourOriginalRosterReplayKeys width pattern p k := by
  intro table
  induction h generalizing k with
  | zero =>
    change k = jobs*L d at hk
    subst k
    exact (fourOriginalRosterReplayKeys_terminal width pattern p).symm
  | succ h ih =>
    have hClock : k < jobs*L d := by omega
    have hTail : (k+1)+h = jobs*L d := by omega
    let E := fourOriginalRosterKeyAtCut width pattern hClock
    rw [fourOriginalRosterMeasuredTape,fourOriginalRosterKeySuffix,dif_pos hClock,ih (k+1) hTail]
    apply E.injective
    change E (E.symm _) = E (fourOriginalRosterReplayKeys width pattern p k)
    rw [E.apply_symm_apply,fourOriginalRosterReplayKeys_cut]
    refine Prod.ext rfl ?_
    simp only [fourOriginalRosterMeasuredRow,dif_pos hClock,cast_cast,cast_eq,table]

end QSampVerif.Distillation


