-- Prove2me | Definitions.hex_7a.hex_60.Def_weight55_residual_replay_base
-- name    : weight55_residual_replay_base
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T12:41:42.272475+00:00
-- url     : https://prove2.me/theorems/7a60ece5-2416-5537-a817-52c4f7bc831d
-- title:
--   Weight-55 residual replay base
-- statement:
--   The finite replay constructor and its initial satisfiability interface. Every exterior model and every violated residual pair satisfy all $20{,}877$ input and catalogue-blocking clauses. The computational proof uses only standard foundational axioms.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate; a finite, kernel-checkable component of the residual cell-exclusion proof.

import Definitions.hex_fe.hex_40.Def_weight55_residual_replay_data_000
import Definitions.hex_72.hex_00.Def_weight55_residual_replay_data_001
import Definitions.hex_a8.hex_2b.Def_weight55_residual_replay_data_002
import Definitions.hex_0c.hex_cb.Def_weight55_residual_replay_data_003
import Definitions.hex_92.hex_f9.Def_weight55_residual_replay_data_004
import Definitions.hex_c6.hex_d7.Def_weight55_residual_replay_data_005
import Definitions.hex_9d.hex_6b.Def_weight55_residual_replay_data_006
import Definitions.hex_f2.hex_41.Def_weight55_residual_replay_data_007
import Definitions.hex_1d.hex_d1.Def_weight55_residual_replay_data_008
import Definitions.hex_63.hex_00.Def_weight55_residual_replay_data_009
import Definitions.hex_4a.hex_e3.Def_weight55_residual_replay_data_010
import Definitions.hex_0e.hex_f0.Def_weight55_residual_replay_data_011
import Definitions.hex_31.hex_14.Def_weight55_residual_replay_data_012
import Definitions.hex_eb.hex_b2.Def_weight55_residual_replay_data_013
import Definitions.hex_44.hex_c3.Def_weight55_residual_replay_data_014
import Definitions.hex_10.hex_c8.Def_weight55_residual_replay_data_015
import Definitions.hex_f0.hex_46.Def_weight55_residual_replay_data_016
import Definitions.hex_d4.hex_08.Def_weight55_residual_replay_data_017
import Definitions.hex_ac.hex_76.Def_weight55_residual_replay_data_018
import Definitions.hex_c2.hex_b2.Def_weight55_residual_replay_data_019
import Definitions.hex_31.hex_e1.Def_weight55_residual_replay_data_020
import Definitions.hex_4c.hex_09.Def_weight55_residual_replay_data_021
import Definitions.hex_f1.hex_81.Def_weight55_residual_replay_data_022
import Definitions.hex_ce.hex_bd.Def_weight55_residual_replay_data_023
import Definitions.hex_a0.hex_53.Def_weight55_residual_replay_data_024
import Definitions.hex_b6.hex_c5.Def_weight55_residual_replay_data_025
import Definitions.hex_d0.hex_98.Def_weight55_residual_replay_data_026
import Definitions.hex_79.hex_9b.Def_weight55_residual_replay_data_027
import Definitions.hex_c2.hex_97.Def_weight55_residual_replay_data_028
import Definitions.hex_53.hex_20.Def_weight55_residual_replay_data_029
import Definitions.hex_a1.hex_ab.Def_weight55_residual_replay_data_030
import Definitions.hex_88.hex_d2.Def_weight55_residual_replay_data_031
import Definitions.hex_e3.hex_e1.Def_weight55_residual_replay_data_032
import Definitions.hex_67.hex_8f.Def_weight55_residual_replay_data_033
import Definitions.hex_f5.hex_12.Def_weight55_residual_replay_data_034
import Definitions.hex_d6.hex_89.Def_weight55_residual_replay_data_035
import Definitions.hex_93.hex_f8.Def_weight55_residual_replay_data_036
import Definitions.hex_26.hex_2d.Def_weight55_residual_replay_data_037
import Definitions.hex_71.hex_b2.Def_weight55_residual_replay_data_038
import Definitions.hex_37.hex_dc.Def_weight55_residual_replay_data_039
import Definitions.hex_8d.hex_85.Def_weight55_residual_replay_data_040
import Definitions.hex_88.hex_0f.Def_weight55_residual_replay_data_041
import Definitions.hex_69.hex_34.Def_weight55_residual_replay_data_042
import Definitions.hex_ac.hex_90.Def_weight55_residual_replay_data_043
import Definitions.hex_d5.hex_41.Def_weight55_residual_replay_data_044
import Definitions.hex_37.hex_2f.Def_weight55_residual_replay_data_045
import Definitions.hex_ef.hex_36.Def_weight55_residual_replay_data_046
import Definitions.hex_6e.hex_82.Def_weight55_residual_replay_data_047
import Definitions.hex_75.hex_fc.Def_weight55_residual_replay_data_048
import Definitions.hex_36.hex_a6.Def_sudoku16_xor_weight55_exterior_cell_exclusions

set_option maxHeartbeats 0
set_option maxRecDepth 1048576
set_option Elab.async false
set_option exponentiation.threshold 2048
open ExteriorCellExclusions Weight55Exterior

namespace FiniteReplay

/-- Literals are numbered in adjacent positive-negative pairs. -/
def holds (a : Nat → Bool) (i : Nat) : Bool := if i % 2 = 0 then a (i / 2) else !(a (i / 2))
def dual (i : Nat) : Nat := if i % 2 = 0 then i+1 else i-1
def Sat (a : Nat → Bool) (c : Nat) : Prop := ∃ i, c.testBit i = true ∧ holds a i = true
def singleton (i : Nat) : Nat := 2^i
def submask (x y : Nat) : Bool := (x &&& y) == x

private theorem sat_mono {a x y} (h : submask x y = true) (sx : Sat a x) : Sat a y := by
  obtain ⟨i, hi, lit⟩ := sx
  have eq : x &&& y = x := beq_iff_eq.mp h
  have := congrArg (fun n : Nat => n.testBit i) eq
  exact ⟨i, by simpa [Nat.testBit_and, hi] using this, lit⟩

private theorem sat_or {a x y} : Sat a (x ||| y) ↔ Sat a x ∨ Sat a y := by
  simp only [Sat, Nat.testBit_or, Bool.or_eq_true]
  grind

private theorem sat_single {a i} : Sat a (singleton i) ↔ holds a i = true := by
  simp [Sat, singleton, Nat.testBit_two_pow]

private theorem opposite (a : Nat → Bool) (i : Nat) : holds a (dual i) = !holds a i := by
  unfold dual holds
  split <;> rename_i h
  · rw [if_neg (by omega : ¬ (i+1)%2=0), show (i+1)/2=i/2 by omega]
  · rw [if_pos (by omega : (i-1)%2=0), show (i-1)/2=i/2 by omega]
    simp

/-- Each hint gives a previous clause number and a proposed surviving literal.
    An empty remainder is the terminal conflict. -/
def rup (db : Nat → Nat) (limit excluded : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (j,p) :: more =>
    j < limit && (if more.isEmpty then submask (db j) excluded
      else submask (db j) (excluded ||| singleton p) &&
        rup db limit (excluded ||| singleton (dual p)) more)

theorem rup_sound {db limit excluded hints a}
    (h : rup db limit excluded hints = true)
    (previous : ∀ j < limit, Sat a (db j)) : Sat a excluded := by
  classical
  apply Classical.byContradiction
  intro bad
  induction hints generalizing excluded with
  | nil => simp [rup] at h
  | cons jp more ih =>
    rcases jp with ⟨j,p⟩
    simp only [rup, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨smaller, h⟩ := h
    have sj := previous j smaller
    split at h
    · exact bad (sat_mono h sj)
    · obtain ⟨incl, rest⟩ := Bool.and_eq_true_iff.mp h
      have sp := (sat_or.mp (sat_mono incl sj)).resolve_left bad
      have off : ¬ Sat a (excluded ||| singleton (dual p)) := by
        rw [sat_or, sat_single, opposite, sat_single.mp sp]
        simp [bad]
      exact ih rest off


def path (db : Nat → Nat) (lim : Nat) : Nat → Nat → Nat → Bool
  | 0,_,_ => false
  | n+1,c,w =>
    let j := w % 1048576
    let m := db j
    j < lim && (submask m c ||
      (let p := (m ^^^ (m &&& c)).log2
       submask m (c ||| singleton p) && path db lim n (c ||| singleton (dual p)) (w >>> 20)))
theorem path_sound {db lim a n c w}
    (h : path db lim n c w = true) (prev : ∀ j < lim, Sat a (db j)) : Sat a c := by
  induction n generalizing c w with
  | zero => simp [path] at h
  | succ n ih =>
    simp only [path, Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
    obtain ⟨lt,h|⟨incl,next⟩⟩ := h
    · exact sat_mono h (prev _ lt)
    · apply Classical.byContradiction
      intro bad
      have pos := (sat_or.mp (sat_mono incl (prev _ lt))).resolve_left bad
      have more := ih next
      rw [sat_or,sat_single,opposite,sat_single.mp pos] at more
      simp [bad] at more
def batch (db : Nat → Nat) : Nat → List Nat → Bool
  | _,[] => true
  | i,w::ws => path db i (w.log2/20) (db i) w && batch db (i+1) ws
theorem batch_sound {db a i ws} (ok : batch db i ws = true)
    (prev : ∀ j < i, Sat a (db j)) : ∀ j < i+ws.length, Sat a (db j) := by
  induction ws generalizing i with
  | nil => simpa using prev
  | cons w ws ih =>
    obtain ⟨checked,rest⟩ := Bool.and_eq_true_iff.mp ok
    have here := path_sound checked prev
    have next : ∀ j < i+1, Sat a (db j) := by
      intro j hj
      by_cases h : j=i
      · exact h ▸ here
      · exact prev j (by omega)
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih rest next

/-- Sequence of independently checked sixteen-row replay batches. -/
def batches (db : Nat → Nat) (i : Nat) : List (List Nat) → Bool
  | [] => true
  | w::ws => batch db i w && batches db (i+w.length) ws

theorem batches_sound {db a i bss} (ok : batches db i bss = true)
    (prev : ∀ j < i, Sat a (db j)) :
    ∀ j < i + (bss.map List.length).sum, Sat a (db j) := by
  induction bss generalizing i with
  | nil => simpa using prev
  | cons w ws ih =>
    obtain ⟨checked,rest⟩ := Bool.and_eq_true_iff.mp ok
    have next := batch_sound checked prev
    have out := ih rest next
    simpa [Nat.add_assoc] using out

theorem batches_sound_eq {db a i bss} (ok : batches db i bss = true) {stop : Nat}
    (total : i + (bss.map List.length).sum = stop)
    (prev : ∀ j < i, Sat a (db j)) : ∀ j < stop, Sat a (db j) := by
  rw [← total]
  exact batches_sound ok prev
end FiniteReplay


private def inputs (j : Nat) := let m := Xor55Public.inputDb j; if m &&& heavy = 0 then m else 3
private theorem inputOK {a : Nat → Bool} (h : Model a) : ∀ j < 20480, FastRUP.Sat a (inputs j) := by
  intro j hj
  unfold inputs
  dsimp only
  split
  next ok => exact h j hj ok
  next =>
    cases hh : a 0
    · exact ⟨1,by decide, by simpa [FastRUP.holds] using hh⟩
    · exact ⟨0,by decide,hh⟩

private def packed (k : Nat) : Nat :=
  if k < 432 then Weight55ResidualReplayData.packed000 k else
  if k < 864 then Weight55ResidualReplayData.packed001 (k - 432) else
  if k < 1296 then Weight55ResidualReplayData.packed002 (k - 864) else
  if k < 1728 then Weight55ResidualReplayData.packed003 (k - 1296) else
  if k < 2160 then Weight55ResidualReplayData.packed004 (k - 1728) else
  if k < 2592 then Weight55ResidualReplayData.packed005 (k - 2160) else
  if k < 3024 then Weight55ResidualReplayData.packed006 (k - 2592) else
  if k < 3456 then Weight55ResidualReplayData.packed007 (k - 3024) else
  if k < 3888 then Weight55ResidualReplayData.packed008 (k - 3456) else
  if k < 4320 then Weight55ResidualReplayData.packed009 (k - 3888) else
  if k < 4752 then Weight55ResidualReplayData.packed010 (k - 4320) else
  if k < 5184 then Weight55ResidualReplayData.packed011 (k - 4752) else
  if k < 5616 then Weight55ResidualReplayData.packed012 (k - 5184) else
  if k < 6048 then Weight55ResidualReplayData.packed013 (k - 5616) else
  if k < 6480 then Weight55ResidualReplayData.packed014 (k - 6048) else
  if k < 6912 then Weight55ResidualReplayData.packed015 (k - 6480) else
  if k < 7344 then Weight55ResidualReplayData.packed016 (k - 6912) else
  if k < 7776 then Weight55ResidualReplayData.packed017 (k - 7344) else
  if k < 8208 then Weight55ResidualReplayData.packed018 (k - 7776) else
  if k < 8640 then Weight55ResidualReplayData.packed019 (k - 8208) else
  if k < 9072 then Weight55ResidualReplayData.packed020 (k - 8640) else
  if k < 9504 then Weight55ResidualReplayData.packed021 (k - 9072) else
  if k < 9936 then Weight55ResidualReplayData.packed022 (k - 9504) else
  if k < 10368 then Weight55ResidualReplayData.packed023 (k - 9936) else
  if k < 10800 then Weight55ResidualReplayData.packed024 (k - 10368) else
  if k < 11232 then Weight55ResidualReplayData.packed025 (k - 10800) else
  if k < 11664 then Weight55ResidualReplayData.packed026 (k - 11232) else
  if k < 12096 then Weight55ResidualReplayData.packed027 (k - 11664) else
  if k < 12528 then Weight55ResidualReplayData.packed028 (k - 12096) else
  if k < 12960 then Weight55ResidualReplayData.packed029 (k - 12528) else
  if k < 13392 then Weight55ResidualReplayData.packed030 (k - 12960) else
  if k < 13824 then Weight55ResidualReplayData.packed031 (k - 13392) else
  if k < 14256 then Weight55ResidualReplayData.packed032 (k - 13824) else
  if k < 14688 then Weight55ResidualReplayData.packed033 (k - 14256) else
  if k < 15120 then Weight55ResidualReplayData.packed034 (k - 14688) else
  if k < 15552 then Weight55ResidualReplayData.packed035 (k - 15120) else
  if k < 15984 then Weight55ResidualReplayData.packed036 (k - 15552) else
  if k < 16416 then Weight55ResidualReplayData.packed037 (k - 15984) else
  if k < 16848 then Weight55ResidualReplayData.packed038 (k - 16416) else
  if k < 17280 then Weight55ResidualReplayData.packed039 (k - 16848) else
  if k < 17712 then Weight55ResidualReplayData.packed040 (k - 17280) else
  if k < 18144 then Weight55ResidualReplayData.packed041 (k - 17712) else
  if k < 18576 then Weight55ResidualReplayData.packed042 (k - 18144) else
  if k < 19008 then Weight55ResidualReplayData.packed043 (k - 18576) else
  if k < 19440 then Weight55ResidualReplayData.packed044 (k - 19008) else
  if k < 19872 then Weight55ResidualReplayData.packed045 (k - 19440) else
  if k < 20304 then Weight55ResidualReplayData.packed046 (k - 19872) else
  if k < 20736 then Weight55ResidualReplayData.packed047 (k - 20304) else
  Weight55ResidualReplayData.packed048 (k - 20736)
private def initial (j : Nat) : Nat :=
  if j < 20480 then inputs j else block (j - 20480)

private def derived (n : Nat) : Nat :=
  ((packed (n/16)) >>> (512*(n%16))) % (2^512)

private def db (j : Nat) : Nat :=
  if j < 20877 then initial j else derived (j - 20877)

private def pickCell (t : Fin 397) (i : Fin 227) : Nat :=
  if layout t (left (29 + i.val)) then right (29 + i.val) else left (29 + i.val)

private def blockCheck (j : Nat) : Bool :=
  if h : j < 397 then decide (∀ i : Fin 227,
    (block j).testBit (2 * pickCell ⟨j,h⟩ i) = true) else true

private def blockRun (l : Nat) : Nat → Bool
  | 0 => true
  | n+1 => blockCheck (l+n) && blockRun l n

private def BlockGood (l h : Nat) := ∀ j, l ≤ j → j < h → blockCheck j = true

private theorem blockRangeOf (l n : Nat) (h : blockRun l n = true) : BlockGood l (l+n) := by
  induction n with
  | zero => intro j lo hi; omega
  | succ n ih =>
    obtain ⟨last,prev⟩ := Bool.and_eq_true_iff.mp h
    intro j lo hi
    by_cases b : j < l+n
    · exact ih prev j lo b
    · exact (show j = l+n by omega) ▸ last

private theorem blockCombine (l m h : Nat) (x : BlockGood l m) (y : BlockGood m h) : BlockGood l h := by
  intro j lo hi
  by_cases cut : j < m
  · exact x j lo cut
  · exact y j (by omega) hi

private theorem b0 : BlockGood 0 16 := blockRangeOf 0 16 (by decide)
private theorem b16 : BlockGood 16 32 := blockRangeOf 16 16 (by decide)
private theorem b32 : BlockGood 32 48 := blockRangeOf 32 16 (by decide)
private theorem b48 : BlockGood 48 64 := blockRangeOf 48 16 (by decide)
private theorem b64 : BlockGood 64 80 := blockRangeOf 64 16 (by decide)
private theorem b80 : BlockGood 80 96 := blockRangeOf 80 16 (by decide)
private theorem b96 : BlockGood 96 112 := blockRangeOf 96 16 (by decide)
private theorem b112 : BlockGood 112 128 := blockRangeOf 112 16 (by decide)
private theorem b128 : BlockGood 128 144 := blockRangeOf 128 16 (by decide)
private theorem b144 : BlockGood 144 160 := blockRangeOf 144 16 (by decide)
private theorem b160 : BlockGood 160 176 := blockRangeOf 160 16 (by decide)
private theorem b176 : BlockGood 176 192 := blockRangeOf 176 16 (by decide)
private theorem b192 : BlockGood 192 208 := blockRangeOf 192 16 (by decide)
private theorem b208 : BlockGood 208 224 := blockRangeOf 208 16 (by decide)
private theorem b224 : BlockGood 224 240 := blockRangeOf 224 16 (by decide)
private theorem b240 : BlockGood 240 256 := blockRangeOf 240 16 (by decide)
private theorem b256 : BlockGood 256 272 := blockRangeOf 256 16 (by decide)
private theorem b272 : BlockGood 272 288 := blockRangeOf 272 16 (by decide)
private theorem b288 : BlockGood 288 304 := blockRangeOf 288 16 (by decide)
private theorem b304 : BlockGood 304 320 := blockRangeOf 304 16 (by decide)
private theorem b320 : BlockGood 320 336 := blockRangeOf 320 16 (by decide)
private theorem b336 : BlockGood 336 352 := blockRangeOf 336 16 (by decide)
private theorem b352 : BlockGood 352 368 := blockRangeOf 352 16 (by decide)
private theorem b368 : BlockGood 368 384 := blockRangeOf 368 16 (by decide)
private theorem b384 : BlockGood 384 397 := blockRangeOf 384 13 (by decide)
private theorem allBlockBits : BlockGood 0 397 := (blockCombine 0 192 397 (blockCombine 0 96 192 (blockCombine 0 48 96 (blockCombine 0 16 48 b0 (blockCombine 16 32 48 b16 b32)) (blockCombine 48 64 96 b48 (blockCombine 64 80 96 b64 b80))) (blockCombine 96 144 192 (blockCombine 96 112 144 b96 (blockCombine 112 128 144 b112 b128)) (blockCombine 144 160 192 b144 (blockCombine 160 176 192 b160 b176)))) (blockCombine 192 288 397 (blockCombine 192 240 288 (blockCombine 192 208 240 b192 (blockCombine 208 224 240 b208 b224)) (blockCombine 240 256 288 b240 (blockCombine 256 272 288 b256 b272))) (blockCombine 288 336 397 (blockCombine 288 304 336 b288 (blockCombine 304 320 336 b304 b320)) (blockCombine 336 368 397 (blockCombine 336 352 368 b336 b352) (blockCombine 368 384 397 b368 b384)))))

/-- No catalogue layout contains either forbidden placement; pickCell therefore
selects a positive blocker literal at an endpoint occupied by the counterexample. -/
private theorem blockBit (t : Fin 397) (i : Fin 227) :
    (block t.val).testBit (2 * pickCell t i) = true := by
  have h := allBlockBits t.val (Nat.zero_le _) t.isLt
  rw [blockCheck, dif_pos t.isLt, decide_eq_true_eq] at h
  exact h i

private theorem initialSat {a : Nat → Bool} (model : Model a) (i : Fin 227)
    (pair : a (left (29+i.val)) = true ∧ a (right (29+i.val)) = true) :
    ∀ j < 20877, FiniteReplay.Sat a (db j) := by
  intro j hj
  by_cases original : j < 20480
  · rw [db, if_pos (by omega : j < 20877), initial, if_pos original]
    exact inputOK model j original
  · have blocker : j < 20877 := hj
    rw [db, if_pos blocker, initial, if_neg original]
    let t : Fin 397 := ⟨j - 20480, by omega⟩
    change FiniteReplay.Sat a (block t.val)
    have selected : a (pickCell t i) = true := by
      unfold pickCell
      split
      · exact pair.2
      · exact pair.1
    exact ⟨2 * pickCell t i, blockBit t i, by simpa [FiniteReplay.holds] using selected⟩


/-- Public, reducible handles used by separately compiled certificate chunks. -/
def certDb (j : Nat) : Nat := db j

theorem certInitialSat {a : Nat → Bool} (model : Model a) (i : Fin 227)
    (pair : a (left (29+i.val)) = true ∧ a (right (29+i.val)) = true) :
    ∀ j < 20877, FiniteReplay.Sat a (certDb j) := by
  intro j hj
  exact initialSat model i pair j hj

#print axioms certInitialSat


