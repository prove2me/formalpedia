-- Prove2me | Definitions.hex_42.hex_d3.Def_DSubmissionAdaptiveNativeAdaptiveSignedRoutingRAM
-- name    : DSubmissionAdaptiveNativeAdaptiveSignedRoutingRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T17:10:07.687766+00:00
-- url     : https://prove2.me/theorems/42d38f2e-8137-5af6-9151-b9e605e14306
-- title:
--   D module Submission.AdaptiveNative.AdaptiveSignedRoutingRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # One occupied prefix extension for adaptive signed routing

Each tape entry contains a positional address and a sign bit. Appending
one digit map uses the trusted RAM's tabulation, division and remainder.
-/

namespace AdaptiveDFT.AdaptiveSignedRoutingRAM

open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open Finset

noncomputable section

abbrev Cell := p w w
abbrev Input := p (a Cell) (a Cell)
abbrev RowInput := p Input w

def natOp {t : Ty} (op : NOp) (f g : Prog false t w) : Prog false t w :=
  .comp (.fork f g) (.atom (.int op))

def span : Prog false Input w := .comp (.atom .snd) (.atom .len)

def size : Prog false Input w :=
  natOp .mul (.comp (.atom .fst) (.atom .len)) span

def rowSpan : Prog false RowInput w := .comp (.atom .fst) span

def digit : Prog false RowInput Cell :=
  .comp (.fork (.comp (.atom .fst) (.atom .fst)) (natOp .div (.atom .snd) rowSpan))
    (.atom .look)

def prior : Prog false RowInput Cell :=
  .comp (.fork (.comp (.atom .fst) (.atom .snd)) (natOp .mod (.atom .snd) rowSpan))
    (.atom .look)

def address : Prog false RowInput w :=
  natOp .add (natOp .mul (.comp digit (.atom .fst)) rowSpan) (.comp prior (.atom .fst))

def sign : Prog false RowInput w :=
  natOp .mod (natOp .add (.comp digit (.atom .snd)) (.comp prior (.atom .snd)))
    (.atom (.lit 2))

/-- Append a digit map to a previously materialized low-order prefix. -/
def extend : Prog false Input (a Cell) := .tab size (.fork address sign)

def liftSpec (digits previous : Tape (ℕ × ℕ)) (i : ℕ) : ℕ × ℕ :=
  let d := digits.look (i / previous.len) (0, 0)
  let q := previous.look (i % previous.len) (0, 0)
  (d.1 * previous.len + q.1, (d.2 + q.2) % 2)

/-- Every occupied routing entry points inside its own tape and carries one bit. -/
def bounded (v : Tape (ℕ × ℕ)) : Prop :=
  ∀ i < v.len, let entry := v.look i (0, 0); entry.1 < v.len ∧ entry.2 < 2

theorem entry_bounds (digits previous : Tape (ℕ × ℕ))
    (hp : 0 < previous.len) (hdigits : bounded digits) (hprevious : bounded previous)
    {i : ℕ} (hi : i < digits.len * previous.len) :
    let d := digits.look (i / previous.len) (0, 0)
    let q := previous.look (i % previous.len) (0, 0)
    d.1 * previous.len + q.1 < digits.len * previous.len ∧
      d.1 < digits.len ∧ q.1 < previous.len ∧ d.2 < 2 ∧ q.2 < 2 := by
  have hd := hdigits _ ((Nat.div_lt_iff_lt_mul hp).mpr hi)
  have hq := hprevious (i % previous.len) (Nat.mod_lt i hp)
  refine ⟨?_, hd.1, hq.1, hd.2, hq.2⟩
  have hnext := Nat.mul_le_mul_right previous.len (Nat.succ_le_of_lt hd.1)
  rw [Nat.succ_mul] at hnext
  exact (Nat.add_lt_add_left hq.1 _).trans_le hnext

/-- A complete prefix step has linear charged work and linear word peaks
in the extended tape length. The output specification includes every entry. -/
theorem extend_ok (digits previous : Tape (ℕ × ℕ)) (hd : 0 < digits.len)
    (hp : 0 < previous.len) (hdigits : bounded digits) (hprevious : bounded previous) :
    (run extend (digits, previous)).OK
      (Tape.tab (digits.len * previous.len) (liftSpec digits previous))
      (128 * (digits.len * previous.len + 1)) (digits.len * previous.len + 4) := by
  let volume := digits.len * previous.len
  have hvolD : digits.len ≤ volume := by
    dsimp [volume]
    exact Nat.le_mul_of_pos_right _ hp
  have hvolP : previous.len ≤ volume := by
    dsimp [volume]
    exact Nat.le_mul_of_pos_left _ hd
  have hrow (i : ℕ) (hi : i < volume) :
      ((Code.fork address sign).run () ((digits, previous), i)).OK
        (liftSpec digits previous i) 96 (volume + 4) := by
    have hb := entry_bounds digits previous hp hdigits hprevious hi
    have hdiv : i / previous.len ≤ i := Nat.div_le_self _ _
    have hmod : i % previous.len < previous.len := Nat.mod_lt _ hp
    rcases hb with ⟨haddr, hadi, hadj, hsi, hsj⟩
    have hprod : (digits.look (i / previous.len) (0, 0)).1 * previous.len ≤ volume :=
      (Nat.mul_le_mul_right _ hadi.le)
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [address, sign, prior, digit, rowSpan, span, natOp, Code.run,
        Atom.run, NOp.run, Bill.pay, Bill.pass, Bill.one, Bill.word, Ty.blank,
        liftSpec, max_le_iff, and_true] <;> omega
  have htab := Bill.tab_ok (fun _ => 96) volume (volume + 4) ((0, 0) : ℕ × ℕ)
    (by omega) hrow
  have hsize : (run size (digits, previous)).OK volume 12 (volume + 4) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [run, size, natOp, span, Code.run, Atom.run, NOp.run, Bill.pass,
        Bill.pay, Bill.one, Bill.word, max_le_iff, and_true] <;>
      dsimp [volume] <;> omega
  have hfull := (hsize.pass htab).pay (t := 1) (show 0 ≤ volume + 4 by omega)
  change ((run size (digits, previous)).pass
    (fun l => Bill.tab l ((0, 0) : ℕ × ℕ) (fun i => (Code.fork address sign).run ()
      ((digits, previous), i)))).pay 1 0 |>.OK _ _ _
  exact hfull.mono (by simp; omega) le_rfl

/-- Tensor products are built by prefix extension in their original digit order. -/
def liftColumns (digits : Tape (ℕ × ℕ)) : ℕ → Tape (ℕ × ℕ)
  | 0 => Tape.tab 1 (fun _ => (0, 0))
  | k + 1 =>
    let prior := liftColumns digits k
    Tape.tab (digits.len * prior.len) (liftSpec digits prior)

theorem liftColumns_len (digits : Tape (ℕ × ℕ)) (k : ℕ) :
    (liftColumns digits k).len = digits.len ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [liftColumns, Tape.len_tab, ih, pow_succ, mul_comm]

theorem liftColumns_bounded (digits : Tape (ℕ × ℕ)) (hd : 0 < digits.len)
    (h : bounded digits) (k : ℕ) : bounded (liftColumns digits k) := by
  induction k with
  | zero => simp [bounded, liftColumns, Tape.look_tab]
  | succ k ih =>
    intro i hi
    rw [liftColumns, Tape.len_tab] at hi
    have hp : 0 < (liftColumns digits k).len := by
      rw [liftColumns_len]
      positivity
    have hentry := entry_bounds digits (liftColumns digits k) hp h ih hi
    rw [liftColumns, Tape.look_tab, if_pos hi, Tape.len_tab]
    exact ⟨hentry.1, Nat.mod_lt _ (by decide)⟩

/-- Distinct rows of a routing table have distinct physical addresses. -/
def injectiveAddress (v : Tape (ℕ × ℕ)) : Prop :=
  ∀ i < v.len, ∀ j < v.len, (v.look i (0, 0)).1 = (v.look j (0, 0)).1 → i = j

theorem address_parts {span x y u v : ℕ} (hu : u < span) (hv : v < span)
    (h : x * span + u = y * span + v) : x = y ∧ u = v := by
  have hstep {a b c : ℕ} (hab : a < b) (hc : c < span) :
      a * span + c < b * span := by
    have ht := Nat.mul_le_mul_right span (Nat.succ_le_of_lt hab)
    rw [Nat.succ_mul] at ht
    exact (Nat.add_lt_add_left hc _).trans_le ht
  have he : x = y := by
    rcases lt_trichotomy x y with hlt | he | hgt
    · have := hstep hlt hu
      omega
    · exact he
    · have := hstep hgt hv
      omega
  subst y
  exact ⟨rfl, by omega⟩

/-- Materialized addresses stay collision-free through the whole tensor
lift whenever the one-digit address map is a permutation. -/
theorem liftColumns_injective (digits : Tape (ℕ × ℕ)) (hd : 0 < digits.len)
    (hb : bounded digits) (hperm : injectiveAddress digits) (k : ℕ) :
    injectiveAddress (liftColumns digits k) := by
  induction k with
  | zero =>
    intro i hi j hj _
    change i < 1 at hi
    change j < 1 at hj
    omega
  | succ k ih =>
    let prev := liftColumns digits k
    have hp : 0 < prev.len := by
      dsimp [prev]
      rw [liftColumns_len]
      positivity
    have hbprev := liftColumns_bounded digits hd hb k
    intro i hi j hj he
    change i < digits.len * prev.len at hi
    change j < digits.len * prev.len at hj
    change ((Tape.tab (digits.len * prev.len) (liftSpec digits prev)).look i (0, 0)).1 =
      ((Tape.tab (digits.len * prev.len) (liftSpec digits prev)).look j (0, 0)).1 at he
    rw [Tape.look_tab, Tape.look_tab, if_pos hi, if_pos hj] at he
    have hr := address_parts
      (hbprev (i % prev.len) (Nat.mod_lt i hp)).1
      (hbprev (j % prev.len) (Nat.mod_lt j hp)).1 he
    have hq := hperm (i / prev.len) ((Nat.div_lt_iff_lt_mul hp).mpr hi)
      (j / prev.len) ((Nat.div_lt_iff_lt_mul hp).mpr hj) hr.1
    have hm := ih (i % prev.len) (Nat.mod_lt i hp)
      (j % prev.len) (Nat.mod_lt j hp) hr.2
    calc
      i = prev.len * (i / prev.len) + i % prev.len := (Nat.div_add_mod i prev.len).symm
      _ = j := by rw [hq, hm, Nat.div_add_mod]

abbrev ColumnsInput := p (a Cell) w
abbrev StageInput := p ColumnsInput (p w (a Cell))

def start : Prog false ColumnsInput (a Cell) :=
  .tab (.atom (.lit 1)) (.fork (.atom (.lit 0)) (.atom (.lit 0)))

def stagePair : Prog false StageInput Input :=
  .fork (.comp (.atom .fst) (.atom .fst)) (.comp (.atom .snd) (.atom .snd))

/-- Materialize the entire signed tensor routing table from one digit map. -/
def columns : Prog false ColumnsInput (a Cell) :=
  .loop (.atom .snd) start (.comp stagePair extend)

theorem positive_powers_sum (base k : ℕ) (hb : 2 ≤ base) :
    (∑ j ∈ range k, base ^ (j + 1)) ≤ 2 * base ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have hm : 2 * base ^ k ≤ base ^ (k + 1) := by
      rw [pow_succ, mul_comm 2]
      exact Nat.mul_le_mul_left _ hb
    omega

/-- Full RAM program, including all intermediate allocations, in linear work
and with linear word peaks in the final table's volume. -/
theorem columns_ok (digits : Tape (ℕ × ℕ)) (hc : 2 ≤ digits.len)
    (hb : bounded digits) (k : ℕ) :
    (run columns (digits, k)).OK (liftColumns digits k)
      (600 * (digits.len ^ k + 1)) (digits.len ^ k + 4) := by
  let cap := digits.len ^ k + 4
  have hd : 0 < digits.len := by omega
  have hcap : k ≤ cap := by
    have h := (Nat.lt_two_pow_self (n := k)).le.trans (Nat.pow_le_pow_left hc k)
    omega
  have hstart : (run start (digits, k)).OK (liftColumns digits 0) 12 cap := by
    have hr (i : ℕ) (_ : i < 1) :
        ((Code.fork (.atom (.lit 0)) (.atom (.lit 0)) :
          Prog false (p ColumnsInput w) Cell).run () ((digits, k), i)).OK (0, 0) 3 cap := by
      refine ⟨rfl, ?_, ?_, ?_⟩ <;>
        norm_num [Code.run, Atom.run, Bill.word, Bill.pass, Bill.one]
    have ht := Bill.tab_ok (fun _ => 3) 1 cap ((0, 0) : ℕ × ℕ) (by dsimp [cap]; omega) hr
    have hl : (run (.atom (.lit 1) : Prog false ColumnsInput w) (digits, k)).OK 1 1 cap :=
      Bill.word_ok (by dsimp [cap]; omega)
    exact ((hl.pass ht).pay (t := 1) (by omega : 0 ≤ cap)).mono (by decide) le_rfl
  have hstage (i : ℕ) (hi : i < k) :
      ((Code.comp stagePair extend).run () ((digits, k), (i, liftColumns digits i))).OK
        (liftColumns digits (i + 1)) (128 * (digits.len ^ (i + 1) + 1) + 8) cap := by
    have hp : 0 < (liftColumns digits i).len := by
      rw [liftColumns_len]
      positivity
    have hx := extend_ok digits (liftColumns digits i) hd hp hb (liftColumns_bounded digits hd hb i)
    have hsz : digits.len * (liftColumns digits i).len = digits.len ^ (i + 1) := by
      rw [liftColumns_len, pow_succ, mul_comm]
    have hbound : digits.len ^ (i + 1) + 4 ≤ cap := by
      dsimp [cap]
      exact Nat.add_le_add_right (Nat.pow_le_pow_right hd (by omega)) _
    have hpairs : (stagePair.run () ((digits, k), (i, liftColumns digits i))).OK
        (digits, liftColumns digits i) 7 cap := by
      refine ⟨rfl, ?_, ?_, ?_⟩ <;>
        norm_num [stagePair, Code.run, Atom.run, Bill.pass, Bill.pay, Bill.one]
    have hq := (hpairs.pass (hx.mono (by rw [hsz]) (by rwa [hsz]))).pay
      (t := 1) (by omega : 0 ≤ cap)
    exact hq.mono (by omega) le_rfl
  have hloop := Bill.native_steps_ok (v := liftColumns digits)
    (f := fun i v => (Code.comp stagePair extend).run () ((digits, k), (i, v)))
    (fun i => 128 * (digits.len ^ (i + 1) + 1) + 8) k cap hcap hstage
  have hcount : (run (.atom .snd : Prog false ColumnsInput w) (digits, k)).OK k 1 cap :=
    Bill.one_ok _ _
  let runStage (i : ℕ) (v : Tape (ℕ × ℕ)) :=
    (Code.comp stagePair extend).run () ((digits, k), (i, v))
  let runLoop (len : ℕ) :=
    (run start (digits, k)).pass (fun v => Bill.steps v runStage len)
  have hl := hstart.pass (f := fun v => Bill.steps v runStage k) hloop
  have hpays := (hcount.pass (f := runLoop) hl).pay (t := 1) (by omega : 0 ≤ cap)
  have hsum : (∑ i ∈ range k, (128 * (digits.len ^ (i + 1) + 1) + 8 + 1)) ≤
      530 * digits.len ^ k := by
    have hterm (i : ℕ) : 128 * (digits.len ^ (i + 1) + 1) + 8 + 1 ≤
        265 * digits.len ^ (i + 1) := by
      have hn : 0 < digits.len ^ (i + 1) := by positivity
      omega
    calc
      _ ≤ ∑ i ∈ range k, 265 * digits.len ^ (i + 1) := sum_le_sum fun i _ => hterm i
      _ = 265 * ∑ i ∈ range k, digits.len ^ (i + 1) := by rw [mul_sum]
      _ ≤ _ := by
        have hm := positive_powers_sum digits.len k hc
        omega
  exact hpays.mono (by omega) le_rfl

namespace Butterfly

abbrev LayerInput (cl : Paint) := p w (a (c cl))
abbrev LayerRow (cl : Paint) := p (LayerInput cl) w

def stride {cl : Paint} : Prog false (LayerRow cl) w :=
  .comp (.atom .fst) (.atom .fst)

def index {cl : Paint} : Prog false (LayerRow cl) w := .atom .snd

def read {cl : Paint} (loc : Prog false (LayerRow cl) w) :
    Prog false (LayerRow cl) (c cl) :=
  .comp (.fork (.comp (.atom .fst) (.atom .snd)) loc) (.atom .look)

def side {cl : Paint} : Prog false (LayerRow cl) w :=
  natOp .mod (natOp .div index stride) (.atom (.lit 2))

def row {cl : Paint} : Prog false (LayerRow cl) (c cl) :=
  .ifz side
    (.comp (.fork (read index) (read (natOp .add index stride))) (.atom (.add cl)))
    (.comp (.fork (read (natOp .sub index stride)) (read index)) (.atom (.sub cl)))

def length {cl : Paint} : Prog false (LayerInput cl) w :=
  .comp (.atom .snd) (.atom .len)

/-- A direct Walsh layer, including the leftover high-bit layers of the
adaptive solver. The supplied stride is the weight of the active bit. -/
def layer {cl : Paint} : Prog false (LayerInput cl) (a (c cl)) := .tab length row

def layerEntry (s : ℕ) (v : Tape ℂ) (i : ℕ) : ℂ :=
  if (i / s) % 2 = 0 then v.look i 0 + v.look (i + s) 0
  else v.look (i - s) 0 - v.look i 0

/-- The direct layer reads only actual partners when the tape consists
of whole pairs of stride-sized blocks. -/
theorem partner_in_bounds {s blocks i : ℕ} (hs : 0 < s) (hi : i < 2 * blocks * s) :
    if (i / s) % 2 = 0 then i + s < 2 * blocks * s
    else s ≤ i ∧ i - s < 2 * blocks * s := by
  have hq : i / s < 2 * blocks := (Nat.div_lt_iff_lt_mul hs).mpr hi
  have hrem : i % s < s := Nat.mod_lt i hs
  have hsplit : i = i / s * s + i % s := by
    rw [mul_comm (i / s)]
    exact (Nat.div_add_mod i s).symm
  split
  · rename_i hbit
    have hnext : i / s + 2 ≤ 2 * blocks := by omega
    have hprod := Nat.mul_le_mul_right s hnext
    have hsum : i / s * s + s + s ≤ 2 * blocks * s := by
      rw [Nat.add_mul, two_mul] at hprod
      simpa only [add_assoc] using hprod
    omega
  · rename_i hbit
    have ht : 1 ≤ i / s := by
      by_contra hn
      have hz : i / s = 0 := Nat.eq_zero_of_not_pos hn
      exact hbit (by simp [hz])
    have hprod := Nat.mul_le_mul_right s ht
    simp only [one_mul] at hprod
    exact ⟨hprod.trans (by omega), (Nat.sub_le _ _).trans_lt hi⟩

/-- Charge a complete direct layer with the same bound on any scalar paint.
The arithmetic reads the supplied tape and does not construct permutations. -/
theorem layer_ok (cl : Paint) (s : ℕ) (v : Tape ℂ) :
    (run (layer (cl := cl)) (s, v)).OK (Tape.tab v.len (layerEntry s v))
      (64 * (v.len + 1)) (v.len + s + 4) := by
  let cap := v.len + s + 4
  have hlen : (run (length (cl := cl)) (s, v)).OK v.len 3 cap := by
    exact ⟨rfl, by norm_num [run, length, Code.run, Atom.run, Bill.pass, Bill.pay,
      Bill.one, Bill.word], by
      simp [run, length, Code.run, Atom.run, Bill.pass, Bill.pay, Bill.one, Bill.word, cap]
      omega,
      by simp [run, length, Code.run, Atom.run, Bill.pass, Bill.pay, Bill.one, Bill.word]⟩
  have hrow (i : ℕ) (hi : i < v.len) :
      ((row (cl := cl)).run () ((s, v), i)).OK (layerEntry s v i) 48 cap := by
    have hdiv : i / s ≤ i := Nat.div_le_self _ _
    have hmod : i / s % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases h : i / s % 2 = 0 <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [row, side, read, index, stride, natOp, Code.run, Atom.run, NOp.run,
        Bill.pay, Bill.pass, Bill.one, Bill.word, Ty.blank, layerEntry, h, cap] <;>
      omega
  have htab := Bill.tab_ok (fun _ => 48) v.len cap (0 : ℂ) (by dsimp [cap]; omega) hrow
  have hrun := (hlen.pass htab).pay (t := 1) (show 0 ≤ cap by omega)
  exact hrun.mono (by simp; omega) le_rfl

/-- A direct column pass starts at the specified stride and doubles it
after each layer. The count is finite and supplied by the caller. -/
def iterLayers (s : ℕ) (v : Tape ℂ) : ℕ → Tape ℂ
  | 0 => v
  | k + 1 =>
    let previous := iterLayers s v k
    Tape.tab previous.len (layerEntry (s * 2 ^ k) previous)

theorem iterLayers_len (s : ℕ) (v : Tape ℂ) (k : ℕ) :
    (iterLayers s v k).len = v.len := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [iterLayers] using ih

abbrev DirectInput (cl : Paint) := p w (LayerInput cl)
abbrev DirectStage (cl : Paint) := p (DirectInput cl) (p w (LayerInput cl))

def state {cl : Paint} : Prog false (DirectStage cl) (LayerInput cl) :=
  .comp (.atom .snd) (.atom .snd)

def advance {cl : Paint} : Prog false (DirectStage cl) w :=
  natOp .mul (.comp state (.atom .fst)) (.atom (.lit 2))

def stage {cl : Paint} : Prog false (DirectStage cl) (LayerInput cl) :=
  .fork advance (.comp state layer)

/-- The actual bounded RAM loop for a direct range of Walsh layers. -/
def direct {cl : Paint} : Prog false (DirectInput cl) (a (c cl)) :=
  .comp (.loop (.atom .fst) (.atom .snd) stage) (.atom .snd)

theorem direct_ok (cl : Paint) (s : ℕ) (v : Tape ℂ) (k : ℕ) :
    (run (direct (cl := cl)) (k, (s, v))).OK (iterLayers s v k)
      (96 * (v.len + 1) * (k + 1)) (v.len + s * 2 ^ k + k + 4) := by
  let cap := v.len + s * 2 ^ k + k + 4
  let spec (i : ℕ) : ℕ × Tape ℂ := (s * 2 ^ i, iterLayers s v i)
  let body (i : ℕ) (r : ℕ × Tape ℂ) := (stage (cl := cl)).run () ((k, (s, v)), (i, r))
  have hs (i : ℕ) (hi : i < k) :
      (body i (spec i)).OK (spec (i + 1)) (64 * (v.len + 1) + 16) cap := by
    let input := ((k, (s, v)), (i, spec i))
    have hstride : s * 2 ^ i ≤ s * 2 ^ k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hi.le)
    have hnext : s * 2 ^ (i + 1) ≤ s * 2 ^ k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    have ha : ((advance (cl := cl)).run () input).OK (s * 2 ^ (i + 1)) 9 cap := by
      have he : s * 2 ^ i * 2 = s * 2 ^ (i + 1) := by rw [pow_succ, mul_assoc]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [advance, state, natOp, input, spec, Code.run, Atom.run, NOp.run,
          Bill.one, Bill.word, Bill.pass, Bill.pay, he, cap]
      omega
    have hget : ((state (cl := cl)).run () input).OK (spec i) 3 cap := by
      refine ⟨rfl, ?_, ?_, ?_⟩ <;>
        norm_num [state, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay, cap]
    have hl := layer_ok cl (s * 2 ^ i) (iterLayers s v i)
    have hlayer :
        (run (layer (cl := cl)) (spec i)).OK (iterLayers s v (i + 1))
          (64 * (v.len + 1)) cap := by
      refine hl.mono ?_ ?_
      · rw [iterLayers_len]
      · rw [iterLayers_len]
        dsimp [cap]
        omega
    have hr := (hget.pass hlayer).pay (t := 1) (by omega : 0 ≤ cap)
    have hfork : (body i (spec i)).OK (spec (i + 1))
        (64 * (v.len + 1) + 16) cap := by
      unfold body stage
      rw [Code.run]
      change ((advance (cl := cl)).run () input |>.pass (fun y =>
        (((state (cl := cl)).run () input).pass (run (layer (cl := cl)))).pay 1 0 |>.pass
          (fun t => Bill.one (y, t)))).OK _ _ _
      -- The pass forwards the proven stride to the layer result.
      exact (ha.pass (f := fun y =>
        (((state (cl := cl)).run () input).pass (run (layer (cl := cl)))).pay 1 0 |>.pass
          (fun t => Bill.one (y, t))) (hr.pass (Bill.one_ok _ cap))).mono (by omega) le_rfl
    exact hfork
  have hlo := Bill.native_steps_ok (v := spec) (f := body)
    (fun _ => 64 * (v.len + 1) + 16) k cap (by dsimp [cap]; omega) hs
  have hinit : (Bill.one (s, v)).OK (spec 0) 1 cap := by
    simpa [spec, iterLayers] using Bill.one_ok (s, v) cap
  have hcount : (Bill.one k).OK k 1 cap := Bill.one_ok _ _
  let loop (j : ℕ) := (Bill.one (s, v)).pass (fun state => Bill.steps state body j)
  have hp := (hcount.pass (f := loop) (hinit.pass (f := fun r => Bill.steps r body k) hlo)).pay
    (t := 1) (by omega : 0 ≤ cap)
  have hout : (Bill.one (spec k).2).OK (iterLayers s v k) 1 cap := Bill.one_ok _ _
  have hfull := (hp.pass (f := fun x => Bill.one x.2) hout).pay (t := 1)
    (by omega : 0 ≤ cap)
  apply hfull.mono _ le_rfl
  simp only [sum_const, card_range, nsmul_eq_mul]
  have hwork : 64 * (v.len + 1) + 16 + 1 ≤ 81 * (v.len + 1) := by omega
  have hsum := Nat.mul_le_mul_left k hwork
  -- Each extra direct pass costs at most a constant per occupied cell.
  nlinarith

end Butterfly

end
end AdaptiveDFT.AdaptiveSignedRoutingRAM


