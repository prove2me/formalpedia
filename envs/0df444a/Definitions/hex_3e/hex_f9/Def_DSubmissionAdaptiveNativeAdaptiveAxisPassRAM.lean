-- Prove2me | Definitions.hex_3e.hex_f9.Def_DSubmissionAdaptiveNativeAdaptiveAxisPassRAM
-- name    : DSubmissionAdaptiveNativeAdaptiveAxisPassRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T16:55:45.937148+00:00
-- url     : https://prove2.me/theorems/3ef9c936-7e32-5200-a758-8c1dde498348
-- title:
--   D module Submission.AdaptiveNative.AdaptiveAxisPassRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # The charged child visits of one occupied unary axis pass

The supplied address tapes describe the independent fibers. A pass gathers
each fiber, invokes the open child exactly at that row, and scatters the
returned tape. The work bound charges the child ledger without multiplying
it by the number of addresses in a fiber.
-/

namespace AdaptiveDFT.AdaptiveAxisPassRAM

open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset

noncomputable section

abbrev Signal := a (c .left)
abbrev Offsets := p (a w) (a w)
abbrev Input := p Offsets Signal
abbrev ChildPort : Port := some (Signal, Signal)
abbrev FiberInput := p Input w
abbrev CellInput := p FiberInput w
abbrev ScatterInput := p Input (a Signal)
abbrev ScatterCell := p ScatterInput w

def natOp {r : Port} {t : Ty} (op : NOp) (f g : Code false r t w) :
    Code false r t w :=
  .comp (.fork f g) (.atom (.int op))

def len {r : Port} {t u : Ty} (tape : Code false r t (a u)) : Code false r t w :=
  .comp tape (.atom .len)

def pick {r : Port} {t u : Ty}
    (tape : Code false r t (a u)) (i : Code false r t w) : Code false r t u :=
  .comp (.fork tape i) (.atom .look)

def bases {r : Port} : Code false r Input (a w) := .comp (.atom .fst) (.atom .fst)
def offsets {r : Port} : Code false r Input (a w) := .comp (.atom .fst) (.atom .snd)
def values {r : Port} : Code false r Input Signal := .atom .snd

def inCell : Code false ChildPort CellInput Input := .comp (.atom .fst) (.atom .fst)
def baseIndex : Code false ChildPort CellInput w :=
  pick (.comp inCell bases) (.comp (.atom .fst) (.atom .snd))
def offsetIndex : Code false ChildPort CellInput w :=
  pick (.comp inCell offsets) (.atom .snd)
def gatherCell : Code false ChildPort CellInput (c .left) :=
  pick (.comp inCell values) (natOp .add baseIndex offsetIndex)

def gather : Code false ChildPort FiberInput Signal :=
  .tab (len (.comp (.atom .fst) offsets)) gatherCell

def visit : Code false ChildPort FiberInput Signal := .comp gather .call

/-- The tape of child outputs. A syntactic child call occurs inside the
outer tabulation and outside the tabulation which builds its input. -/
def fibers : Code false ChildPort Input (a Signal) :=
  .tab (len bases) visit

def scatterData : Code false ChildPort ScatterCell Input :=
  .comp (.atom .fst) (.atom .fst)
def scatterFiberWidth : Code false ChildPort ScatterCell w :=
  len (.comp scatterData offsets)
def scatterRow : Code false ChildPort ScatterCell w :=
  natOp .div (.atom .snd) scatterFiberWidth
def scatterColumn : Code false ChildPort ScatterCell w :=
  natOp .mod (.atom .snd) scatterFiberWidth
def scatterBody : Code false ChildPort ScatterCell (p w (c .left)) :=
  .fork
    (natOp .add (pick (.comp scatterData bases) scatterRow)
      (pick (.comp scatterData offsets) scatterColumn))
    (pick (pick (.comp (.atom .fst) (.atom .snd)) scatterRow) scatterColumn)

def scatterSize : Code false ChildPort ScatterInput w :=
  len (.comp (.atom .fst) values)

/-- An occupied unary pass with its index allocation and both routing
boundaries charged by the RAM. -/
def pass : Code false ChildPort Input Signal :=
  .comp (.fork (.atom .id) fibers) (.sow scatterSize scatterSize scatterBody)

def gathered (u : Input.T) (b : ℕ) : Tape ℂ :=
  Tape.tab u.1.2.len fun i => u.2.look (u.1.1.look b 0 + u.1.2.look i 0) 0

def children (h : Handler ChildPort) (u : Input.T) (b : ℕ) : Bill (Tape ℂ) :=
  h (gathered u b)

def written (h : Handler ChildPort) (u : Input.T) (i : ℕ) : ℕ × ℂ :=
  let b := i / u.1.2.len
  let j := i % u.1.2.len
  (u.1.1.look b 0 + u.1.2.look j 0, (children h u b).val.look j 0)

structure Shape (u : Input.T) : Prop where
  rowPositive : 0 < u.1.1.len
  fiberPositive : 0 < u.1.2.len
  volume : u.1.1.len * u.1.2.len = u.2.len
  inside : ∀ b < u.1.1.len, ∀ j < u.1.2.len,
    u.1.1.look b 0 + u.1.2.look j 0 < u.2.len

theorem base_le (hu : Shape u) : u.1.1.len ≤ u.2.len := by
  rw [← hu.volume]
  exact Nat.le_mul_of_pos_right _ hu.fiberPositive

theorem fiber_le (hu : Shape u) : u.1.2.len ≤ u.2.len := by
  rw [← hu.volume]
  exact Nat.le_mul_of_pos_left _ hu.rowPositive

theorem visit_ok (u : Input.T) (hu : Shape u) (h : Handler ChildPort)
    (cap : ℕ) (hcap : u.2.len + 4 ≤ cap) (b : ℕ) (hb : b < u.1.1.len)
    (hc : (children h u b).valid ∧ (children h u b).peak ≤ cap) :
    (visit.run h (u,b)).OK (children h u b).val
      (64 * (u.1.2.len + 1) + (children h u b).work) cap := by
  have hf := fiber_le hu
  have hrow (j : ℕ) (hj : j < u.1.2.len) :
      (gatherCell.run h ((u,b),j)).OK (u.2.look (u.1.1.look b 0 + u.1.2.look j 0) 0) 36 cap := by
    have hp : u.1.1.look b 0 + u.1.2.look j 0 < u.2.len := hu.inside b hb j hj
    have haddress := hp.le.trans ((Nat.le_add_right u.2.len 4).trans hcap)
    have hleft := (Nat.le_add_right (u.1.1.look b 0) (u.1.2.look j 0)).trans haddress
    have hright := (Nat.le_add_left (u.1.2.look j 0) (u.1.1.look b 0)).trans haddress
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [gatherCell, inCell, baseIndex, offsetIndex, values, bases, offsets,
        pick, natOp, Code.run, Atom.run, NOp.run, Bill.pass, Bill.pay, Bill.one,
        Bill.word, Ty.blank, max_le_iff, haddress, and_true] <;>
      omega
  have hlen : ((len (.comp (.atom .fst) offsets) :
      Code false ChildPort FiberInput w).run h (u,b)).OK u.1.2.len 8 cap := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [len, offsets, Code.run, Atom.run, Bill.pass, Bill.pay, Bill.one,
        Bill.word, max_le_iff, and_true] <;> omega
  have ht := Bill.tab_ok (fun _ => 36) u.1.2.len cap (0 : ℂ) (by omega) hrow
  have hg := (hlen.pass ht).pay (t := 1) (by omega : 0 ≤ cap)
  have hh : ((Code.call : Code false ChildPort Signal Signal).run h (gathered u b)).OK
      (children h u b).val ((children h u b).work + 1) cap :=
    (show (children h u b).OK (children h u b).val (children h u b).work cap
       from ⟨rfl, le_rfl, hc.2, hc.1⟩).pay (by omega)
  have hv := (hg.pass hh).pay (t := 1) (show 0 ≤ cap by omega)
  exact hv.mono (by simp; omega) le_rfl

theorem fibers_ok (u : Input.T) (hu : Shape u) (h : Handler ChildPort)
    (cap : ℕ) (hcap : u.2.len + 4 ≤ cap)
    (hc : ∀ b < u.1.1.len, (children h u b).valid ∧ (children h u b).peak ≤ cap) :
    (fibers.run h u).OK (Tape.tab u.1.1.len fun b => (children h u b).val)
      (192 * (u.2.len + 1) + ∑ b ∈ range u.1.1.len, (children h u b).work) cap := by
  have hb := base_le hu
  have hlen : ((len bases : Code false ChildPort Input w).run h u).OK u.1.1.len 6 cap := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [len, bases, Code.run, Atom.run, Bill.pass, Bill.pay, Bill.one, Bill.word,
        max_le_iff, and_true] <;> omega
  have ht := Bill.tab_ok (fun b => 64 * (u.1.2.len + 1) + (children h u b).work)
    u.1.1.len cap (Tape.empty ℂ) (by omega)
    (fun b hb => visit_ok u hu h cap hcap b hb (hc b hb))
  have hr := (hlen.pass ht).pay (t := 1) (show 0 ≤ cap by omega)
  apply hr.mono _ le_rfl
  simp only [add_assoc, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  have hvol : u.1.1.len * u.1.2.len = u.2.len := hu.volume
  nlinarith only [hvol, hb]

theorem scatter_ok (u : Input.T) (hu : Shape u) (h : Handler ChildPort)
    (cap : ℕ) (hcap : u.2.len + 4 ≤ cap) :
    ((Code.sow scatterSize scatterSize scatterBody).run h
      (u, Tape.tab u.1.1.len fun b => (children h u b).val)).OK
      (Tape.sow u.2.len u.2.len 0 (written h u))
      (192 * (u.2.len + 1)) cap := by
  let bank := Tape.tab u.1.1.len fun b => (children h u b).val
  have hf := fiber_le hu
  have hb := base_le hu
  have hlen : (scatterSize.run h (u, bank)).OK u.2.len 8 cap := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [scatterSize, len, values, Code.run, Atom.run, Bill.pass, Bill.pay,
        Bill.one, Bill.word, max_le_iff, and_true] <;> omega
  have hbody (i : ℕ) (hi : i < u.2.len) :
      (scatterBody.run h ((u, bank), i)).OK (written h u i) 128 cap := by
    have hquot : i / u.1.2.len < u.1.1.len :=
      (Nat.div_lt_iff_lt_mul hu.fiberPositive).mpr (by rwa [hu.volume])
    have hmod : i % u.1.2.len < u.1.2.len := Nat.mod_lt _ hu.fiberPositive
    have hp : u.1.1.look (i / u.1.2.len) 0 + u.1.2.look (i % u.1.2.len) 0 < u.2.len :=
      hu.inside _ hquot _ hmod
    have haddress := hp.le.trans ((Nat.le_add_right u.2.len 4).trans hcap)
    have hleft := (Nat.le_add_right
      (u.1.1.look (i / u.1.2.len) 0) (u.1.2.look (i % u.1.2.len) 0)).trans haddress
    have hright := (Nat.le_add_left
      (u.1.2.look (i % u.1.2.len) 0) (u.1.1.look (i / u.1.2.len) 0)).trans haddress
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [scatterBody, scatterData, scatterFiberWidth, scatterRow, scatterColumn,
        pick, len, bases, offsets, natOp, Code.run, Atom.run, NOp.run, Bill.pass, Bill.pay,
        Bill.one, Bill.word, Ty.blank, max_le_iff, haddress, and_true,
        written, bank, Tape.look_tab,
        if_pos hquot] <;> omega
  have hs := Bill.native_sow_ok (fun _ => 128) u.2.len u.2.len cap (0 : ℂ)
    (by omega) (by omega) hbody
  let f (len count : ℕ) := Bill.sow len count (0 : ℂ) (fun i => scatterBody.run h ((u, bank), i))
  have hc := hlen.pass (f := f u.2.len) hs
  have hg := (hlen.pass (f := fun len => (scatterSize.run h (u, bank)).pass (f len)) hc).pay
    (t := 1) (show 0 ≤ cap by omega)
  exact hg.mono (by simp; omega) le_rfl

/-- The physical open-Code axis pass, including allocation and routing.
Each child bill is added once, at the matching gathered input. -/
theorem pass_ok (u : Input.T) (hu : Shape u) (h : Handler ChildPort)
    (cap : ℕ) (hcap : u.2.len + 4 ≤ cap)
    (hc : ∀ b < u.1.1.len, (children h u b).valid ∧ (children h u b).peak ≤ cap) :
    (pass.run h u).OK (Tape.sow u.2.len u.2.len 0 (written h u))
      (400 * (u.2.len + 1) + ∑ b ∈ range u.1.1.len, (children h u b).work) cap := by
  let bank := Tape.tab u.1.1.len fun b => (children h u b).val
  have hf := fibers_ok u hu h cap hcap hc
  have hp : ((Code.fork (.atom .id) fibers).run h u).OK (u, bank)
      (1 + (192 * (u.2.len + 1) + ∑ b ∈ range u.1.1.len, (children h u b).work) + 1) cap := by
    exact (Bill.one_ok u cap).pass (hf.pass (Bill.one_ok (u, bank) cap))
      |>.mono (by omega) le_rfl
  have hout := (hp.pass (scatter_ok u hu h cap hcap)).pay (t := 1) (show 0 ≤ cap by omega)
  exact hout.mono (by omega) le_rfl

/-! ## Packed bit offsets

The physical axes select one position in each digit. In a left-to-right
scan of the address bits, a selected bit doubles the fiber tape. Any
other bit doubles the base tape. Each doubling preserves order inside
both halves of the extended tape.
-/

def doubleOffsets (stride : ℕ) (t : Tape ℕ) : Tape ℕ :=
  Tape.tab (2 * t.len) fun i => t.look (i % t.len) 0 + (i / t.len) * stride

abbrev DoubleInput := p w (a w)
abbrev DoubleCell := p DoubleInput w

def doubleLen {r : Port} : Code false r DoubleInput w :=
  natOp .mul (.atom (.lit 2)) (len (.atom .snd))

def previousLen {r : Port} : Code false r DoubleCell w :=
  len (.comp (.atom .fst) (.atom .snd))

def doubledCell {r : Port} : Code false r DoubleCell w :=
  natOp .add
    (pick (.comp (.atom .fst) (.atom .snd)) (natOp .mod (.atom .snd) previousLen))
    (natOp .mul (natOp .div (.atom .snd) previousLen) (.comp (.atom .fst) (.atom .fst)))

/-- Produce both halves of the next offset tape in one charged tabulation. -/
def double {r : Port} : Code false r DoubleInput (a w) := .tab doubleLen doubledCell

theorem double_ok {r : Port} (h : Handler r) (stride : ℕ) (t : Tape ℕ)
    (ht : 0 < t.len) (cap : ℕ) (hsize : 2 * t.len + 4 ≤ cap) (hstride : 2 * stride ≤ cap)
    (hentry : ∀ i < t.len, t.look i 0 < stride) :
    (double.run h (stride, t)).OK (doubleOffsets stride t) (96 * (2 * t.len + 1)) cap := by
  have hlen : (doubleLen.run h (stride, t)).OK (2 * t.len) 10 cap := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [doubleLen, len, natOp, Code.run, Atom.run, NOp.run, Bill.pass, Bill.pay,
        Bill.one, Bill.word, max_le_iff, and_true] <;> omega
  have hcell (i : ℕ) (hi : i < 2 * t.len) :
      (doubledCell.run h ((stride,t),i)).OK
        (t.look (i % t.len) 0 + (i / t.len) * stride) 48 cap := by
    have hmod := Nat.mod_lt i ht
    have hdiv := (Nat.div_lt_iff_lt_mul ht).mpr hi
    have hc := hentry _ hmod
    have hmul : (i / t.len) * stride ≤ stride := by
      simpa using Nat.mul_le_mul_right stride (show i / t.len ≤ 1 by omega)
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [doubledCell, previousLen, len, pick, natOp, Code.run, Atom.run, NOp.run,
        Bill.pass, Bill.pay, Bill.one, Bill.word, Ty.blank, max_le_iff, and_true] <;> omega
  have htab := Bill.tab_ok (fun _ => 48) (2 * t.len) cap 0 (by omega) hcell
  exact ((hlen.pass htab).pay (t := 1) (by omega : 0 ≤ cap)).mono (by simp; omega) le_rfl

def bitOffsets (chooseFiber : ℕ → Bool) : ℕ → Tape ℕ × Tape ℕ
  | 0 => (Tape.tab 1 (fun _ => 0), Tape.tab 1 (fun _ => 0))
  | n + 1 =>
      let old := bitOffsets chooseFiber n
      if chooseFiber n then (old.1, doubleOffsets (2 ^ n) old.2)
      else (doubleOffsets (2 ^ n) old.1, old.2)

structure OffsetLayout (u : Tape ℕ × Tape ℕ) (volume : ℕ) : Prop where
  basePositive : 0 < u.1.len
  fiberPositive : 0 < u.2.len
  volume_eq : u.1.len * u.2.len = volume
  inside : ∀ b < u.1.len, ∀ j < u.2.len, u.1.look b 0 + u.2.look j 0 < volume
  unique : ∀ b < u.1.len, ∀ j < u.2.len, ∀ b' < u.1.len, ∀ j' < u.2.len,
    u.1.look b 0 + u.2.look j 0 = u.1.look b' 0 + u.2.look j' 0 → b = b' ∧ j = j'

theorem OffsetLayout.swap {u : Tape ℕ × Tape ℕ} {volume : ℕ} (hu : OffsetLayout u volume) :
    OffsetLayout (u.2, u.1) volume := by
  refine ⟨hu.fiberPositive, hu.basePositive, ?_, ?_, ?_⟩
  · simpa [mul_comm] using hu.volume_eq
  · intro b hb j hj
    simpa [add_comm] using hu.inside j hj b hb
  · intro b hb j hj b' hb' j' hj' he
    have h := hu.unique j hj b hb j' hj' b' hb' (by simpa [add_comm] using he)
    exact ⟨h.2, h.1⟩

theorem OffsetLayout.doubleFiber {u : Tape ℕ × Tape ℕ} {volume : ℕ}
    (hu : OffsetLayout u volume) : OffsetLayout (u.1, doubleOffsets volume u.2) (2 * volume) := by
  let t := u.2.len
  have ht : 0 < t := hu.fiberPositive
  have hquot (i : ℕ) (hi : i < 2 * t) : i / t < 2 :=
    (Nat.div_lt_iff_lt_mul ht).mpr hi
  have hdiv (i : ℕ) : t * (i / t) + i % t = i := Nat.div_add_mod _ _
  have hequiv (i j : ℕ) (hi : i < 2 * t) (hj : j < 2 * t)
      (v w : ℕ) (hv : v < volume) (hw : w < volume)
      (h : v + (i / t) * volume = w + (j / t) * volume) : i / t = j / t ∧ v = w := by
    have hqi := hquot i hi
    have hqj := hquot j hj
    interval_cases hI : i / t
    all_goals
      interval_cases hJ : j / t
      all_goals simp_all
      all_goals omega
  refine ⟨hu.basePositive, ?_, ?_, ?_, ?_⟩
  · simp [doubleOffsets]
    omega
  · simp only [doubleOffsets, Tape.len_tab]
    calc
      _ = 2 * (u.1.len * u.2.len) := by ring
      _ = _ := by rw [hu.volume_eq]
  · intro b hb j hj
    change j < 2 * u.2.len at hj
    simp only [doubleOffsets, Tape.look_tab, if_pos hj]
    have ha := hu.inside b hb (j % t) (Nat.mod_lt _ ht)
    have hq := hquot j hj
    change u.1.look b 0 + (u.2.look (j % t) 0 + (j / t) * volume) < 2 * volume
    interval_cases hJ : j / t <;> simp only [zero_mul, one_mul, add_zero] <;> omega
  · intro b hb j hj b' hb' j' hj' he
    change j < 2 * u.2.len at hj
    change j' < 2 * u.2.len at hj'
    simp only [doubleOffsets, Tape.look_tab, if_pos hj, if_pos hj'] at he
    have hm := Nat.mod_lt j ht
    have hm' := Nat.mod_lt j' ht
    obtain ⟨heq, hval⟩ := hequiv j j' hj hj' _ _
      (hu.inside b hb _ hm) (hu.inside b' hb' _ hm') (by simpa only [add_assoc] using he)
    obtain ⟨heb, hem⟩ := hu.unique b hb _ hm b' hb' _ hm' hval
    exact ⟨heb, by rw [← hdiv j, ← hdiv j', heq, hem]⟩

/-- The numeric address tapes occupy each physical cell once. The
statement holds for any chosen bit set and therefore for the periodic
single-position mask of a tensor axis. -/
theorem bitOffsets_layout (chooseFiber : ℕ → Bool) (bits : ℕ) :
    OffsetLayout (bitOffsets chooseFiber bits) (2 ^ bits) := by
  induction bits with
  | zero =>
      refine ⟨by simp [bitOffsets], by simp [bitOffsets], by simp [bitOffsets], ?_, ?_⟩
      · intro b hb j hj
        have hb' : b = 0 := by change b < 1 at hb; omega
        have hj' : j = 0 := by change j < 1 at hj; omega
        subst b
        subst j
        simp [bitOffsets, Tape.look_tab]
      · intro b hb j hj b' hb' j' hj' _
        change b < 1 at hb
        change j < 1 at hj
        change b' < 1 at hb'
        change j' < 1 at hj'
        omega
  | succ i ih =>
      rw [bitOffsets, pow_succ']
      split_ifs
      · exact ih.doubleFiber
      · exact ih.swap.doubleFiber.swap

theorem bitOffsets_shape (chooseFiber : ℕ → Bool) (bits : ℕ) (values : Tape ℂ)
    (hlen : values.len = 2 ^ bits) : Shape (bitOffsets chooseFiber bits, values) := by
  have h := bitOffsets_layout chooseFiber bits
  exact ⟨h.basePositive, h.fiberPositive, h.volume_eq.trans hlen.symm,
    fun b hb j hj => (h.inside b hb j hj).trans_eq hlen.symm⟩

/-! ## Numeric offset preparation for one tensor axis -/

abbrev OffsetArgs := p (p w w) w
abbrev OffsetState := p Offsets w
abbrev OffsetStep := p OffsetArgs (p w OffsetState)

def selectedBit (axis arity i : ℕ) : Bool := decide (i % arity = axis)

theorem fiber_len (pick : ℕ → Bool) (bits : ℕ) :
    (bitOffsets pick bits).2.len = 2 ^ ((range bits).filter fun i => pick i = true).card := by
  induction bits with
  | zero => simp [bitOffsets]
  | succ i ih =>
    rw [bitOffsets, range_add_one, filter_insert]
    by_cases he : pick i = true
    · have hn : i ∉ ((range i).filter fun j => pick j = true) := by simp
      simp only [he, ite_true, doubleOffsets, Tape.len_tab, card_insert_of_notMem hn, pow_succ', ih]
    · simp [he, ih]

/-- One bit per digit goes to the child. This identifies its actual tape
length with the equal-width ledger used by the recurrence. -/
theorem tensorFiber_len {axis arity : ℕ} (haxis : axis < arity) (columns : ℕ) :
    (bitOffsets (selectedBit axis arity) (columns * arity)).2.len = 2 ^ columns := by
  let position (j : ℕ) := axis + j * arity
  have hpos : 0 < arity := Nat.zero_le axis |>.trans_lt haxis
  have hinj : Function.Injective position := by
    intro s t h
    exact Nat.eq_of_mul_eq_mul_right hpos (Nat.add_left_cancel h)
  have himage : ((range (columns * arity)).filter fun i => selectedBit axis arity i = true) =
      (range columns).image position := by
    ext i
    simp only [mem_filter, mem_range, selectedBit, decide_eq_true_eq, mem_image]
    constructor
    · rintro ⟨hi, hm⟩
      have hrep := Nat.mod_add_div i arity
      rw [hm, mul_comm arity] at hrep
      exact ⟨i / arity, (Nat.div_lt_iff_lt_mul hpos).mpr hi, hrep⟩
    · rintro ⟨j, hj, rfl⟩
      have hlt := Nat.mul_le_mul_right arity (show j + 1 ≤ columns by omega)
      rw [Nat.add_mul, one_mul] at hlt
      constructor
      · dsimp [position]
        omega
      · simp [position, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt haxis]
  rw [fiber_len, himage, card_image_of_injective _ hinj, card_range]

def offsetSpec (axis arity i : ℕ) : OffsetState.T :=
  (bitOffsets (selectedBit axis arity) i, 2 ^ i)

def startOffsets {r : Port} : Code false r OffsetArgs OffsetState :=
  let zeroTape : Code false r OffsetArgs (a w) := .tab (.atom (.lit 1)) (.atom (.lit 0))
  .fork (.fork zeroTape zeroTape) (.atom (.lit 1))

def oldOffsets {r : Port} : Code false r OffsetStep Offsets :=
  .comp (.comp (.atom .snd) (.atom .snd)) (.atom .fst)

def oldStride {r : Port} : Code false r OffsetStep w :=
  .comp (.comp (.atom .snd) (.atom .snd)) (.atom .snd)

def axisNumber {r : Port} : Code false r OffsetStep w :=
  .comp (.comp (.atom .fst) (.atom .fst)) (.atom .fst)

def digitWidth {r : Port} : Code false r OffsetStep w :=
  .comp (.comp (.atom .fst) (.atom .fst)) (.atom .snd)

def bitNumber {r : Port} : Code false r OffsetStep w :=
  natOp .mod (.comp (.atom .snd) (.atom .fst)) digitWidth

def nextOffsets {r : Port} : Code false r OffsetStep OffsetState :=
  let base := Code.comp oldOffsets (.atom .fst)
  let fiber := Code.comp oldOffsets (.atom .snd)
  let test : Code false r OffsetStep w :=
    natOp .add (natOp .sub bitNumber axisNumber) (natOp .sub axisNumber bitNumber)
  .fork
    (.ifz test (.fork base (.comp (.fork oldStride fiber) double))
      (.fork (.comp (.fork oldStride base) double) fiber))
    (natOp .mul (.atom (.lit 2)) oldStride)

/-- Build both packed address tapes from the axis, arity, and bit
width. The third loop-state component carries the next bit stride. -/
def prepareOffsets {r : Port} : Code false r OffsetArgs Offsets :=
  .comp (.loop (.atom .snd) startOffsets nextOffsets) (.atom .fst)

theorem fork_ok {a : Bill α} {b : Bill β} {x : α} {y : β} {w₁ w₂ cap : ℕ}
    (ha : a.OK x w₁ cap) (hb : b.OK y w₂ cap) :
    (a.pass fun v => b.pass fun z => Bill.one (v,z)).OK (x,y) (w₁ + (w₂ + 1)) cap :=
  ha.pass (f := fun v => b.pass fun z => Bill.one (v,z))
    (hb.pass (f := fun z => Bill.one (x,z)) (Bill.one_ok (x,y) cap))

theorem startOffsets_ok {r : Port} (h : Handler r) (axis arity bits cap : ℕ)
    (hcap : 4 ≤ cap) :
    (startOffsets.run h ((axis, arity), bits)).OK (offsetSpec axis arity 0) 24 cap := by
  have ht := Bill.tab_ok (fun _ => 1) 1 cap 0 (by omega)
    (fun _ _ => Bill.word_ok (show 0 ≤ cap by omega))
  have hz := ((Bill.word_ok (show 1 ≤ cap by omega)).pass ht).pay
    (t := 1) (show 0 ≤ cap by omega)
  have hs := fork_ok (fork_ok hz hz) (Bill.word_ok (show 1 ≤ cap by omega))
  exact hs.mono (by norm_num) le_rfl

theorem nextOffsets_ok {r : Port} (h : Handler r) (axis arity bits i cap : ℕ)
    (hi : i < bits) (hcap : 2 ^ bits + 4 ≤ cap) (ha : axis ≤ cap) (hr : arity ≤ cap) :
    (nextOffsets.run h (((axis, arity), bits), (i, offsetSpec axis arity i))).OK
      (offsetSpec axis arity (i + 1)) (200 * (2 ^ (i + 1) + 1)) cap := by
  let u := bitOffsets (selectedBit axis arity) i
  let stride : ℕ := 2 ^ i
  let x : OffsetStep.T := (((axis, arity), bits), (i, (u, stride)))
  have hu := bitOffsets_layout (selectedBit axis arity) i
  have hpos : 1 ≤ stride := Nat.one_le_pow _ _ (by decide)
  have hbound : 2 * stride + 4 ≤ cap := by
    apply le_trans _ hcap
    dsimp [stride]
    rw [← pow_succ']
    exact Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (by omega)) _
  have hi' : i ≤ cap := by
    have hg := Nat.lt_two_pow_self (n := i)
    change i < stride at hg
    omega
  have hb : u.1.len ≤ stride := by
    change _ ≤ 2 ^ i
    rw [← hu.volume_eq]
    exact Nat.le_mul_of_pos_right _ hu.fiberPositive
  have hf : u.2.len ≤ stride := by
    change _ ≤ 2 ^ i
    rw [← hu.volume_eq]
    exact Nat.le_mul_of_pos_left _ hu.basePositive
  have hbase := double_ok h stride u.1 hu.basePositive cap (by omega) (by omega)
    (fun j hj => (Nat.le_add_right _ _).trans_lt (hu.inside j hj 0 hu.fiberPositive))
  have hfiber := double_ok h stride u.2 hu.fiberPositive cap (by omega) (by omega)
    (fun j hj => (Nat.le_add_left _ _).trans_lt (hu.inside 0 hu.basePositive j hj))
  let test : Code false r OffsetStep w :=
    natOp .add (natOp .sub bitNumber axisNumber) (natOp .sub axisNumber bitNumber)
  have htest : (test.run h x).OK
      ((i % arity - axis) + (axis - i % arity)) 64 cap := by
    have hmod := Nat.mod_le i arity
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [test, bitNumber, axisNumber, digitWidth, natOp, x, Code.run, Atom.run,
        NOp.run, Bill.pass, Bill.pay, Bill.one, Bill.word, max_le_iff, and_true] <;> omega
  have hstride : ((natOp .mul (.atom (.lit 2)) oldStride :
      Code false r OffsetStep w).run h x).OK (2 * stride) 12 cap := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [oldStride, natOp, x, Code.run, Atom.run, NOp.run, Bill.pass, Bill.pay,
        Bill.one, Bill.word, max_le_iff, and_true] <;> omega
  let base : Code false r OffsetStep (a w) := .comp oldOffsets (.atom .fst)
  let fiber : Code false r OffsetStep (a w) := .comp oldOffsets (.atom .snd)
  have hbas : (base.run h x).OK u.1 10 cap := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [base, oldOffsets, x, Code.run, Atom.run, Bill.pass, Bill.pay, Bill.one]
  have hfib : (fiber.run h x).OK u.2 10 cap := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [fiber, oldOffsets, x, Code.run, Atom.run, Bill.pass, Bill.pay, Bill.one]
  have hold : ((oldStride : Code false r OffsetStep w).run h x).OK stride 6 cap := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [oldStride, x, Code.run, Atom.run, Bill.pass, Bill.pay, Bill.one]
  have hpairBase := fork_ok hold hbas
  have hpairFiber := fork_ok hold hfib
  have hdoubleBase := (hpairBase.pass hbase).pay (t := 1) (by omega : 0 ≤ cap)
  have hdoubleFiber := (hpairFiber.pass hfiber).pay (t := 1) (by omega : 0 ≤ cap)
  let left : Code false r OffsetStep Offsets :=
    .fork base (.comp (.fork oldStride fiber) double)
  let right : Code false r OffsetStep Offsets :=
    .fork (.comp (.fork oldStride base) double) fiber
  have hleft : (left.run h x).OK (u.1, doubleOffsets stride u.2)
      (10 + (6 + (10 + 1) + 96 * (2 * u.2.len + 1) + 1 + 1)) cap :=
    fork_ok hbas hdoubleFiber
  have hright := (show (right.run h x).OK (doubleOffsets stride u.1, u.2) _ cap
    from fork_ok hdoubleBase hfib)
  let choice (v : ℕ) := if v = 0 then left.run h x else right.run h x
  by_cases he : i % arity = axis
  · have hzero : (i % arity - axis) + (axis - i % arity) = 0 := by omega
    have hc : (choice ((i % arity - axis) + (axis - i % arity))).OK
        (u.1, doubleOffsets stride u.2) (96 * (2 * u.2.len + 1) + 29) cap := by
      dsimp only [choice]
      rw [hzero, if_pos (rfl : (0 : ℕ) = 0)]
      exact hleft.mono (by omega) le_rfl
    have hbranch := (htest.pass (f := choice) hc).pay (t := 1) (by omega : 0 ≤ cap)
    have hstep := fork_ok hbranch hstride
    rw [show offsetSpec axis arity (i + 1) = ((u.1, doubleOffsets stride u.2), 2 * stride) by
      simp only [offsetSpec, bitOffsets, selectedBit, decide_eq_true_eq, he, ite_true, pow_succ', u, stride]]
    apply hstep.mono _ le_rfl
    rw [pow_succ']
    change _ ≤ 200 * (2 * stride + 1)
    omega
  · have hn : (i % arity - axis) + (axis - i % arity) ≠ 0 := by omega
    have hc : (choice ((i % arity - axis) + (axis - i % arity))).OK
        (doubleOffsets stride u.1, u.2) (96 * (2 * u.1.len + 1) + 29) cap := by
      dsimp only [choice]
      rw [if_neg hn]
      exact hright.mono (by omega) le_rfl
    have hbranch := (htest.pass (f := choice) hc).pay (t := 1) (by omega : 0 ≤ cap)
    have hstep := fork_ok hbranch hstride
    rw [show offsetSpec axis arity (i + 1) = ((doubleOffsets stride u.1, u.2), 2 * stride) by
      simp only [offsetSpec, bitOffsets, selectedBit, decide_eq_true_eq, he, ite_false, pow_succ', u, stride]]
    apply hstep.mono _ le_rfl
    rw [pow_succ']
    change _ ≤ 200 * (2 * stride + 1)
    omega

theorem stride_sum (bits : ℕ) :
    (∑ j ∈ range bits, (2 : ℕ) ^ (j + 1)) ≤ 2 * 2 ^ bits := by
  induction bits with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ]
    have hp : (2 : ℕ) ^ (j + 1) = 2 * 2 ^ j := pow_succ' ..
    omega

/-- The entire offset preparation is linear in the occupied physical
row, with every intermediate tabulation charged. -/
theorem prepareOffsets_ok {r : Port} (h : Handler r) (axis arity bits cap : ℕ)
    (hcap : 2 ^ bits + 4 ≤ cap) (ha : axis ≤ cap) (hr : arity ≤ cap) :
    (prepareOffsets.run h ((axis, arity), bits)).OK
      (bitOffsets (selectedBit axis arity) bits) (900 * (2 ^ bits + 1)) cap := by
  let u : OffsetArgs.T := ((axis, arity), bits)
  let runStep (i : ℕ) (s : OffsetState.T) := nextOffsets.run h (u,(i,s))
  have hb : bits ≤ cap :=
    (Nat.lt_two_pow_self (n := bits)).le.trans ((Nat.le_add_right _ _).trans hcap)
  have hsteps := Bill.native_steps_ok (v := offsetSpec axis arity) (f := runStep)
    (fun i => 200 * (2 ^ (i + 1) + 1)) bits cap hb
    (fun i hi => nextOffsets_ok h axis arity bits i cap hi hcap ha hr)
  have hinit := startOffsets_ok h axis arity bits cap ((Nat.le_add_left _ _).trans hcap)
  have hcore := hinit.pass (f := fun s => Bill.steps s runStep bits) hsteps
  have hloop := ((Bill.one_ok bits cap).pass
    (f := fun n => (startOffsets.run h u).pass (fun s => Bill.steps s runStep n)) hcore).pay
    (t := 1) (by omega : 0 ≤ cap)
  have hout := (hloop.pass (f := fun s => Bill.one s.1)
    (Bill.one_ok (bitOffsets (selectedBit axis arity) bits) cap)).pay
    (t := 1) (by omega : 0 ≤ cap)
  apply hout.mono _ le_rfl
  have hsum : (∑ i ∈ range bits, (200 * ((2 : ℕ) ^ (i + 1) + 1) + 1)) ≤ 802 * 2 ^ bits := by
    calc
      _ ≤ ∑ i ∈ range bits, 401 * (2 : ℕ) ^ (i + 1) := by
        apply sum_le_sum
        intro i _
        have h := Nat.one_le_pow (i + 1) 2 (by decide)
        omega
      _ = 401 * (∑ i ∈ range bits, (2 : ℕ) ^ (i + 1)) := by rw [mul_sum]
      _ ≤ _ := by have := stride_sum bits; omega
  omega

/-- A tensor axis from the numeric layout and the occupied data tape. -/
abbrev TensorInput := p OffsetArgs Signal

def tensorPass : Code false ChildPort TensorInput Signal :=
  .comp (.fork (.comp (.atom .fst) prepareOffsets) (.atom .snd)) pass

theorem tensorPass_ok (h : Handler ChildPort) (axis arity bits cap : ℕ) (v : Tape ℂ)
    (hlen : v.len = 2 ^ bits) (hcap : v.len + 4 ≤ cap) (ha : axis ≤ cap) (hr : arity ≤ cap) :
    let u := (bitOffsets (selectedBit axis arity) bits, v)
    (∀ b < u.1.1.len, (children h u b).valid ∧ (children h u b).peak ≤ cap) →
    (tensorPass.run h (((axis, arity), bits), v)).OK
      (Tape.sow v.len v.len 0 (written h u))
      (1310 * (v.len + 1) + ∑ b ∈ range u.1.1.len, (children h u b).work) cap := by
  intro u hc
  let args : OffsetArgs.T := ((axis, arity), bits)
  have ho := prepareOffsets_ok h axis arity bits cap (by rwa [hlen] at hcap) ha hr
  have hp := ((Bill.one_ok args cap).pass
    (f := fun a => prepareOffsets.run h a) ho).pay (t := 1) (by omega : 0 ≤ cap)
  have hargs := fork_ok hp (Bill.one_ok v cap)
  have hr := pass_ok u (bitOffsets_shape (selectedBit axis arity) bits v hlen) h cap hcap hc
  have hrun := (hargs.pass (f := fun a => pass.run h a) hr).pay (t := 1) (by omega : 0 ≤ cap)
  have hvol : u.2.len = 2 ^ bits := hlen
  exact hrun.mono (by omega) le_rfl

end
end AdaptiveDFT.AdaptiveAxisPassRAM


