-- Prove2me | Definitions.hex_bc.hex_27.Def_DSubmissionAdaptiveNativeLinearBundleRAM
-- name    : DSubmissionAdaptiveNativeLinearBundleRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T17:04:00.821971+00:00
-- url     : https://prove2.me/theorems/bc273fd9-82e2-54db-a700-0e19a0b03e5e
-- title:
--   D module Submission.AdaptiveNative.LinearBundleRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_3e.hex_f9.Def_DSubmissionAdaptiveNativeAdaptiveAxisPassRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # One charged bundle of jointly transformed axes

The mask tape gives a flag for every axis in one column. At each address
bit the program consults that flag and extends exactly one of the base and
fiber lists. It invokes one child on each occupied base, and returns the
input directly for a bundle with no selected bits.
-/

namespace AdaptiveDFT.LinearBundleRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveAxisPassRAM
noncomputable section

abbrev Args := p (a w) w
abbrev Step := p Args (p w OffsetState)

def selected (flags : Tape ℕ) (i : ℕ) := decide (flags.look (i % flags.len) 0 ≠ 0)

def axes (flags : Tape ℕ) := (range flags.len).filter fun j => flags.look j 0 ≠ 0

def natOp {r : Port} {t : Ty} (op : NOp) (f g : Code false r t w) :
    Code false r t w := .comp (.fork f g) (.atom (.int op))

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

/-- A bundle across `f` columns carries all selected bits together in
each child. Its other bits enumerate the independent child calls. -/
theorem dimensions (flags : Tape ℕ) (f : ℕ) (hA : 0 < flags.len) :
    let u := bitOffsets (selected flags) (f * flags.len)
    u.2.len = 2^(f*(axes flags).card) ∧ u.1.len = 2^(f*(flags.len-(axes flags).card)) := by
  let A := flags.len
  let D := axes flags
  let position (z : ℕ × ℕ) := z.1*A+z.2
  have image : ((range (f*A)).filter (fun i => selected flags i = true)) =
      ((range f) ×ˢ D).image position := by
    ext i
    simp only [mem_filter,mem_range,selected,decide_eq_true_eq,mem_image,mem_product]
    constructor
    · rintro ⟨hi,h⟩
      refine ⟨(i/A,i%A),⟨(Nat.div_lt_iff_lt_mul hA).mpr hi,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt i hA),h⟩⟩,?_⟩
      exact (Nat.div_add_mod' i A)
    · rintro ⟨⟨j,x⟩,⟨hj,hx⟩,rfl⟩
      obtain ⟨hh,hn⟩ := mem_filter.mp hx
      have hxA : x < A := mem_range.mp hh
      have hbound := Nat.mul_le_mul_right A (show j+1 ≤ f by omega)
      rw [Nat.add_mul,one_mul] at hbound
      refine ⟨by dsimp [position]; omega,?_⟩
      simpa [position,A,Nat.mul_add_mod,Nat.mod_eq_of_lt hxA] using hn
  have inj : Set.InjOn position ↑((range f) ×ˢ D) := by
    rintro ⟨j,x⟩ hj ⟨j',x'⟩ hj' he
    have hx : x < A := mem_range.mp (mem_filter.mp (mem_product.mp hj).2).1
    have hx' : x' < A := mem_range.mp (mem_filter.mp (mem_product.mp hj').2).1
    change j*A+x = j'*A+x' at he
    have hxEq := congrArg (fun n => n % A) he
    change (j*A+x)%A = (j'*A+x')%A at hxEq
    simp [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hx'] at hxEq
    obtain rfl := hxEq
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right hA (Nat.add_right_cancel he)) rfl
  have hf : (bitOffsets (selected flags) (f*A)).2.len = 2^(f*D.card) := by
    rw [fiber_len,image,card_image_of_injOn inj,card_product,card_range]
  refine ⟨hf,?_⟩
  have hprod := (bitOffsets_layout (selected flags) (f*A)).volume_eq
  rw [hf] at hprod
  have hcard : D.card ≤ A := (card_le_card (filter_subset ..)).trans_eq (card_range _)
  have hsum : f*(A-D.card)+f*D.card = f*A := by rw [←Nat.mul_add,Nat.sub_add_cancel hcard]
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2^(f*D.card))
  rw [←pow_add,hsum]
  exact hprod

def offsetSpec (flags : Tape ℕ) (i : ℕ) : OffsetState.T :=
  (bitOffsets (selected flags) i, 2 ^ i)

def startOffsets {r : Port} : Code false r Args OffsetState :=
  let zeroTape : Code false r Args (a w) := .tab (.atom (.lit 1)) (.atom (.lit 0))
  .fork (.fork zeroTape zeroTape) (.atom (.lit 1))

def oldOffsets {r : Port} : Code false r Step Offsets :=
  .comp (.comp (.atom .snd) (.atom .snd)) (.atom .fst)

def oldStride {r : Port} : Code false r Step w :=
  .comp (.comp (.atom .snd) (.atom .snd)) (.atom .snd)

def flag {r : Port} : Code false r Step w :=
  let mask : Code false r Step (a w) := .comp (.atom .fst) (.atom .fst)
  let j := natOp .mod (.comp (.atom .snd) (.atom .fst)) (.comp mask (.atom .len))
  .comp (.fork mask j) (.atom .look)

def nextOffsets {r : Port} : Code false r Step OffsetState :=
  let base := Code.comp oldOffsets (.atom .fst)
  let fiber := Code.comp oldOffsets (.atom .snd)
  let test : Code false r Step w :=
    natOp .sub (.atom (.lit 1)) flag
  .fork
    (.ifz test (.fork base (.comp (.fork oldStride fiber) double))
      (.fork (.comp (.fork oldStride base) double) fiber))
    (natOp .mul (.atom (.lit 2)) oldStride)

/-- Build both packed address tapes from the flag table and physical bit
width. The third loop-state component carries the next bit stride. -/
def prepare {r : Port} : Code false r Args Offsets :=
  .comp (.loop (.atom .snd) startOffsets nextOffsets) (.atom .fst)

theorem fork_ok {a : Bill α} {b : Bill β} {x : α} {y : β} {w₁ w₂ cap : ℕ}
    (ha : a.OK x w₁ cap) (hb : b.OK y w₂ cap) :
    (a.pass fun v => b.pass fun z => Bill.one (v,z)).OK (x,y) (w₁ + (w₂ + 1)) cap :=
  ha.pass (f := fun v => b.pass fun z => Bill.one (v,z))
    (hb.pass (f := fun z => Bill.one (x,z)) (Bill.one_ok (x,y) cap))

theorem startOffsets_ok {r : Port} (h : Handler r) (flags : Tape ℕ) (bits cap : ℕ)
    (hcap : 4 ≤ cap) :
    (startOffsets.run h (flags, bits)).OK (offsetSpec flags 0) 24 cap := by
  have ht := Bill.tab_ok (fun _ => 1) 1 cap 0 (by omega)
    (fun _ _ => Bill.word_ok (show 0 ≤ cap by omega))
  have hz := ((Bill.word_ok (show 1 ≤ cap by omega)).pass ht).pay
    (t := 1) (show 0 ≤ cap by omega)
  have hs := fork_ok (fork_ok hz hz) (Bill.word_ok (show 1 ≤ cap by omega))
  exact hs.mono (by norm_num) le_rfl

theorem nextOffsets_ok {r : Port} (h : Handler r) (flags : Tape ℕ) (bits i cap : ℕ)
    (hi : i < bits) (hcap : 2 ^ bits + 4 ≤ cap) (hr : flags.len ≤ cap) :
    (nextOffsets.run h ((flags, bits), (i, offsetSpec flags i))).OK
      (offsetSpec flags (i + 1)) (200 * (2 ^ (i + 1) + 1)) cap := by
  let u := bitOffsets (selected flags) i
  let stride : ℕ := 2 ^ i
  let x : Step.T := ((flags, bits), (i, (u, stride)))
  have hu := bitOffsets_layout (selected flags) i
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
  let test : Code false r Step w :=
    natOp .sub (.atom (.lit 1)) flag
  have htest : (test.run h x).OK
      (1 - flags.look (i % flags.len) 0) 64 cap := by
    have hmod := Nat.mod_le i flags.len
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [test,flag,natOp,x,Code.run,Atom.run,NOp.run,Bill.pass,Bill.pay,Bill.one,
        Bill.word,Ty.blank,max_le_iff,and_true] <;> omega
  have hstride : ((natOp .mul (.atom (.lit 2)) oldStride :
      Code false r Step w).run h x).OK (2 * stride) 12 cap := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [oldStride, natOp, x, Code.run, Atom.run, NOp.run, Bill.pass, Bill.pay,
        Bill.one, Bill.word, max_le_iff, and_true] <;> omega
  let base : Code false r Step (a w) := .comp oldOffsets (.atom .fst)
  let fiber : Code false r Step (a w) := .comp oldOffsets (.atom .snd)
  have hbas : (base.run h x).OK u.1 10 cap := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [base, oldOffsets, x, Code.run, Atom.run, Bill.pass, Bill.pay, Bill.one]
  have hfib : (fiber.run h x).OK u.2 10 cap := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [fiber, oldOffsets, x, Code.run, Atom.run, Bill.pass, Bill.pay, Bill.one]
  have hold : ((oldStride : Code false r Step w).run h x).OK stride 6 cap := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [oldStride, x, Code.run, Atom.run, Bill.pass, Bill.pay, Bill.one]
  have hpairBase := fork_ok hold hbas
  have hpairFiber := fork_ok hold hfib
  have hdoubleBase := (hpairBase.pass hbase).pay (t := 1) (by omega : 0 ≤ cap)
  have hdoubleFiber := (hpairFiber.pass hfiber).pay (t := 1) (by omega : 0 ≤ cap)
  let left : Code false r Step Offsets :=
    .fork base (.comp (.fork oldStride fiber) double)
  let right : Code false r Step Offsets :=
    .fork (.comp (.fork oldStride base) double) fiber
  have hleft : (left.run h x).OK (u.1, doubleOffsets stride u.2)
      (10 + (6 + (10 + 1) + 96 * (2 * u.2.len + 1) + 1 + 1)) cap :=
    fork_ok hbas hdoubleFiber
  have hright := (show (right.run h x).OK (doubleOffsets stride u.1, u.2) _ cap
    from fork_ok hdoubleBase hfib)
  let choice (v : ℕ) := if v = 0 then left.run h x else right.run h x
  by_cases he : flags.look (i % flags.len) 0 ≠ 0
  · have hzero : 1 - flags.look (i % flags.len) 0 = 0 := by omega
    have hc : (choice (1 - flags.look (i % flags.len) 0)).OK
        (u.1, doubleOffsets stride u.2) (96 * (2 * u.2.len + 1) + 29) cap := by
      dsimp only [choice]
      rw [hzero, if_pos (rfl : (0 : ℕ) = 0)]
      exact hleft.mono (by omega) le_rfl
    have hbranch := (htest.pass (f := choice) hc).pay (t := 1) (by omega : 0 ≤ cap)
    have hstep := fork_ok hbranch hstride
    rw [show offsetSpec flags (i + 1) = ((u.1, doubleOffsets stride u.2), 2 * stride) by
      simp only [offsetSpec, bitOffsets, selected, decide_eq_true_eq, if_pos he, pow_succ', u, stride]]
    apply hstep.mono _ le_rfl
    rw [pow_succ']
    change _ ≤ 200 * (2 * stride + 1)
    omega
  · have hn : 1 - flags.look (i % flags.len) 0 ≠ 0 := by omega
    have hc : (choice (1 - flags.look (i % flags.len) 0)).OK
        (doubleOffsets stride u.1, u.2) (96 * (2 * u.1.len + 1) + 29) cap := by
      dsimp only [choice]
      rw [if_neg hn]
      exact hright.mono (by omega) le_rfl
    have hbranch := (htest.pass (f := choice) hc).pay (t := 1) (by omega : 0 ≤ cap)
    have hstep := fork_ok hbranch hstride
    rw [show offsetSpec flags (i + 1) = ((doubleOffsets stride u.1, u.2), 2 * stride) by
      simp only [offsetSpec, bitOffsets, selected, decide_eq_true_eq, he, ite_false, pow_succ', u, stride]]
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
theorem prepare_ok {r : Port} (h : Handler r) (flags : Tape ℕ) (bits cap : ℕ)
    (hcap : 2 ^ bits + 4 ≤ cap) (hr : flags.len ≤ cap) :
    (prepare.run h (flags, bits)).OK
      (bitOffsets (selected flags) bits) (900 * (2 ^ bits + 1)) cap := by
  let u : Args.T := (flags, bits)
  let runStep (i : ℕ) (s : OffsetState.T) := nextOffsets.run h (u,(i,s))
  have hb : bits ≤ cap :=
    (Nat.lt_two_pow_self (n := bits)).le.trans ((Nat.le_add_right _ _).trans hcap)
  have hsteps := Bill.native_steps_ok (v := offsetSpec flags) (f := runStep)
    (fun i => 200 * (2 ^ (i + 1) + 1)) bits cap hb
    (fun i hi => nextOffsets_ok h flags bits i cap hi hcap hr)
  have hinit := startOffsets_ok h flags bits cap ((Nat.le_add_left _ _).trans hcap)
  have hcore := hinit.pass (f := fun s => Bill.steps s runStep bits) hsteps
  have hloop := ((Bill.one_ok bits cap).pass
    (f := fun n => (startOffsets.run h u).pass (fun s => Bill.steps s runStep n)) hcore).pay
    (t := 1) (by omega : 0 ≤ cap)
  have hout := (hloop.pass (f := fun s => Bill.one s.1)
    (Bill.one_ok (bitOffsets (selected flags) bits) cap)).pay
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

abbrev Input := p Args Signal

def widthTest : Code false ChildPort AdaptiveAxisPassRAM.Input w :=
  natOp .sub (.comp (.comp (.atom .fst) (.atom .snd)) (.atom .len)) (.atom (.lit 1))

def applyOffsets : Code false ChildPort AdaptiveAxisPassRAM.Input Signal :=
  .ifz widthTest (.atom .snd) pass

/-- Prepare both address lists, skip the empty bundle, and run a joint child
on each gathered fiber of every nonempty bundle. -/
def bundle : Code false ChildPort Input Signal :=
  .comp (.fork (.comp (.atom .fst) prepare) (.atom .snd)) applyOffsets

def childCount (flags : Tape ℕ) (f : ℕ) :=
  if f*(axes flags).card = 0 then 0 else 2^(f*(flags.len-(axes flags).card))

/-- The charged work includes address construction, every gather and scatter,
and one actual child bill at its exact-width input for each spectator fiber. -/
theorem bundle_ok (h : Handler ChildPort) (flags : Tape ℕ) (f cap : ℕ) (v : Tape ℂ)
    (hA : 0 < flags.len) (hlen : v.len = 2^(f*flags.len)) (hcap : v.len+4 ≤ cap)
    (hflags : flags.len ≤ cap) :
    let u := (bitOffsets (selected flags) (f*flags.len), v)
    (∀ b < childCount flags f, (children h u b).valid ∧ (children h u b).peak ≤ cap) →
    (bundle.run h ((flags,f*flags.len),v)).OK
      (if f*(axes flags).card = 0 then v else Tape.sow v.len v.len 0 (written h u))
      (1350*(v.len+1) + ∑ b ∈ range (childCount flags f), (children h u b).work) cap := by
  intro u hc
  obtain ⟨hf,hb⟩ := dimensions flags f hA
  change u.1.2.len = _ at hf
  change u.1.1.len = _ at hb
  have ho := prepare_ok h flags (f*flags.len) cap (hlen ▸ hcap) hflags
  let args : Args.T := (flags,f*flags.len)
  have hp := ((Bill.one_ok args cap).pass (f := fun a => prepare.run h a) ho).pay
    (t:=1) (Nat.zero_le cap)
  have hargs := fork_ok hp (Bill.one_ok v cap)
  have hshape := bitOffsets_shape (selected flags) (f*flags.len) v hlen
  have hwidth : u.1.2.len ≤ v.len := by
    rw [←hshape.volume]
    exact Nat.le_mul_of_pos_left _ hshape.rowPositive
  have ht : (widthTest.run h u).OK (u.1.2.len-1) 15 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;>
      simp [widthTest,natOp,Code.run,Atom.run,NOp.run,Bill.pass,Bill.pay,Bill.one,Bill.word]
    omega
  let branch (z : ℕ) := if z = 0 then Bill.one v else pass.run h u
  by_cases he : f*(axes flags).card = 0
  · have hz : u.1.2.len-1 = 0 := by simp [hf,he]
    have hbranch : (branch (u.1.2.len-1)).OK v 1 cap := by
      simpa [branch,hz] using Bill.one_ok v cap
    have hstep := (ht.pass (f:=branch) hbranch).pay (t:=1) (Nat.zero_le cap)
    have hout := (hargs.pass (f:=fun x => applyOffsets.run h x) hstep).pay (t:=1) (Nat.zero_le cap)
    simp only [if_pos he,childCount,range_zero,sum_empty,add_zero]
    exact hout.mono (by dsimp [args]; rw [←hlen]; omega) le_rfl
  · have hn : 1 < 2^(f*(axes flags).card) := Nat.one_lt_pow (by omega) (by decide)
    have hz : u.1.2.len-1 ≠ 0 := by omega
    have hrest : childCount flags f = u.1.1.len := by rw [childCount,if_neg he,hb]
    rw [hrest] at hc ⊢
    have hpass := pass_ok u hshape h cap hcap hc
    have hbranch : (branch (u.1.2.len-1)).OK (Tape.sow v.len v.len 0 (written h u))
        (400*(v.len+1)+∑ b ∈ range u.1.1.len, (children h u b).work) cap := by
      simpa only [branch,if_neg hz] using hpass
    have hstep := (ht.pass (f:=branch) hbranch).pay (t:=1) (Nat.zero_le cap)
    have hout := (hargs.pass (f:=fun x => applyOffsets.run h x) hstep).pay (t:=1) (Nat.zero_le cap)
    rw [if_neg he]
    exact hout.mono (by dsimp [args]; rw [←hlen]; omega) le_rfl

/-- The dynamic gather supplied to the child contains precisely the chosen
bits in each column. -/
theorem childWidth (flags : Tape ℕ) (f : ℕ) (v : Tape ℂ) (b : ℕ) (hA : 0 < flags.len) :
    (gathered (bitOffsets (selected flags) (f*flags.len),v) b).len = 2^(f*(axes flags).card) :=
  (dimensions flags f hA).1

/-- Total input cells passed to recursive calls. A nonempty active bundle
occupies the whole row exactly once. -/
theorem recursiveVolume (flags : Tape ℕ) (f : ℕ) (hA : 0 < flags.len) :
    childCount flags f * 2^(f*(axes flags).card) =
      if f*(axes flags).card = 0 then 0 else 2^(f*flags.len) := by
  obtain ⟨hf,hb⟩ := dimensions flags f hA
  have hprod := (bitOffsets_layout (selected flags) (f*flags.len)).volume_eq
  by_cases h : f*(axes flags).card = 0
  · simp [childCount,h]
  · simpa only [childCount,if_neg h,←hb,←hf] using hprod

end
end AdaptiveDFT.LinearBundleRAM


