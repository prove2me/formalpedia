-- Prove2me | Definitions.hex_b1.hex_58.Def_DSubmissionAdaptiveNativeNewtonFrequencyDecodeRAM
-- name    : DSubmissionAdaptiveNativeNewtonFrequencyDecodeRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T18:49:27.625181+00:00
-- url     : https://prove2.me/theorems/b158888a-e904-559c-9dc8-134981fee7cb
-- title:
--   D module Submission.AdaptiveNative.NewtonFrequencyDecodeRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Mathlib.Data.Nat.BitIndices

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Word decoding for the Newton repair frequency table

For an offset and frequency mask, recover the node address `offset XOR mask`,
the Newton table index `popcount(offset)`, and the popcount determining the
shift sign. The RAM only has ordinary natural arithmetic. One bounded descent
consumes a bit of each input per level.
-/

namespace AdaptiveDFT.NewtonFrequencyDecodeRAM

open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
noncomputable section

def weight (x : ℕ) := x.bitIndices.length

theorem weight_step (x : ℕ) : weight x = weight (x/2) + x%2 := by
  have h := Nat.mod_lt x (by decide : 0<2)
  by_cases h0 : x%2=0
  · have he : x = 2*(x/2) := by omega
    conv_lhs => rw [he]
    simp [weight,h0]
  · have h1 : x%2=1 := by omega
    have he : x = 2*(x/2)+1 := by omega
    conv_lhs => rw [he]
    simp [weight,h1]

theorem weight_le_width (m x : ℕ) (hx : x < 2^m) : weight x ≤ m := by
  induction m generalizing x with
  | zero =>
    have : x=0 := by simpa using hx
    simp [this,weight]
  | succ m ih =>
    rw [weight_step]
    rw [pow_succ] at hx
    have h := ih (x/2) (by omega)
    omega

def bitSum (x y : ℕ) := (x%2 + y%2)%2

theorem xor_bit (x y : ℕ) : (x ^^^ y)%2 = bitSum x y := by
  have hx := Nat.mod_lt x (by decide : 0<2)
  have hy := Nat.mod_lt y (by decide : 0<2)
  have hz := Nat.mod_lt (x ^^^ y) (by decide : 0<2)
  have ht := Nat.xor_mod_two_eq_one (a := x) (b := y)
  unfold bitSum
  omega

abbrev XY := p w w
abbrev Decoded := p w (p w w)
abbrev Frame := p XY Decoded

def fields (x y : ℕ) : Decoded.T := (x ^^^ y, weight x, weight (x ^^^ y))

def op {r : Port} {s : Ty} (f : NOp) (x y : Code false r s w) : Code false r s w :=
  .comp (.fork x y) (.atom (.int f))

def bothHalf {r : Port} : Code false r XY XY :=
  .fork (op .div (.atom .fst) (.atom (.lit 2))) (op .div (.atom .snd) (.atom (.lit 2)))

def bitX : Prog false Frame w :=
  op .mod (.comp (.atom .fst) (.atom .fst)) (.atom (.lit 2))
def bitY : Prog false Frame w :=
  op .mod (.comp (.atom .fst) (.atom .snd)) (.atom (.lit 2))
def parity : Prog false Frame w := op .mod (op .add bitX bitY) (.atom (.lit 2))
def counts : Prog false Frame (p w w) := .comp (.atom .snd) (.atom .snd)
def rebuild : Prog false Frame Decoded :=
  .fork (op .add (op .mul (.comp (.atom .snd) (.atom .fst)) (.atom (.lit 2))) parity)
    (.fork (op .add (.comp counts (.atom .fst)) bitX) (op .add (.comp counts (.atom .snd)) parity))

def base : Prog false XY Decoded :=
  .fork (.atom (.lit 0)) (.fork (.atom (.lit 0)) (.atom (.lit 0)))
def body : Code false (some (XY,Decoded)) XY Decoded :=
  .comp (.fork (.atom .id) (.comp bothHalf .call)) (.importClosed rebuild)

/-- The bounded bitwise address decoder. Inputs are width, offset, and frequency mask. -/
def decode : Prog false (p w XY) Decoded := .descend base body

theorem rebuild_ok (m x y : ℕ) (hx : x<2^(m+1)) (hy : y<2^(m+1)) :
    (run rebuild ((x,y),fields (x/2) (y/2))).OK (fields x y) 120 (2^(m+1)+m+5) := by
  have hz := Nat.xor_lt_two_pow hx hy
  have hc := weight_le_width _ _ hx
  have hd := weight_le_width _ _ hz
  have wx := weight_step x
  have wz := weight_step (x ^^^ y)
  have zz := Nat.xor_div_two (a:=x) (b:=y)
  have hb := xor_bit x y
  unfold bitSum at hb
  have hadd : (x/2 ^^^ y/2)*2 + ((x%2+y%2)%2) = x ^^^ y := by omega
  have hcx : weight (x/2) + x%2 = weight x := wx.symm
  have hcz : weight (x/2 ^^^ y/2) + ((x%2+y%2)%2) = weight (x ^^^ y) := by
    rw [← hb, ← zz, ← wz]
  refine ⟨?_,?_,?_,?_⟩ <;> simp only [rebuild,bitX,bitY,counts,parity,op,fields,Code.run,Atom.run,
    NOp.run,Bill.pass,Bill.pay,Bill.one,Bill.word,max_le_iff,and_true,hadd,hcx,hcz] <;> omega

theorem recurse_ok (m x y : ℕ) (hx : x<2^m) (hy : y<2^m) :
    (depthRun (base.run ()) body.run m (x,y)).OK (fields x y) (148*m+6) (2^m+m+4) := by
  induction m generalizing x y with
  | zero =>
    have ax : x=0 := by simpa using hx
    have ay : y=0 := by simpa using hy
    subst x; subst y
    refine ⟨rfl,?_,?_,?_⟩ <;>
      norm_num [depthRun,base,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one,Bill.word]
  | succ m ih =>
    let cap := 2^(m+1)+m+5
    let recFn := depthRun (base.run ()) body.run m
    have hx' : x/2 < 2^m := by rw [pow_succ] at hx; omega
    have hy' : y/2 < 2^m := by rw [pow_succ] at hy; omega
    have hrec := (ih (x/2) (y/2) hx' hy').mono le_rfl
      (show 2^m+m+4 ≤ cap by dsimp [cap]; rw [pow_succ]; omega)
    have hh : ((bothHalf (r := some (XY,Decoded))).run recFn (x,y)).OK (x/2,y/2) 13 cap := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [bothHalf,op,Code.run,Atom.run,NOp.run,
        Bill.pass,Bill.pay,Bill.one,Bill.word,cap]
      omega
    have hchild := (hh.pass (f := fun z => (recFn z).pay 1 0)
      (hrec.pay (t:=1) (Nat.zero_le cap))).pay (t:=1) (Nat.zero_le cap)
    have hpair := (Bill.one_ok (x,y) cap).pass (f := fun z =>
      ((Code.comp bothHalf (.call (s:=XY) (t:=Decoded))).run recFn (x,y)).pass
        (fun u => Bill.one (z,u))) (hchild.pass (Bill.one_ok ((x,y),fields (x/2) (y/2)) cap))
    have h := (hpair.pass (f := fun z => (run rebuild z).pay 1 0)
      ((rebuild_ok m x y hx hy).pay (t:=1) (Nat.zero_le cap))).pay (t:=1) (Nat.zero_le cap)
    have hfinal := h.pay (t:=1) (show m+1 ≤ cap by dsimp [cap]; omega)
    exact hfinal.mono (by omega) (by dsimp [cap]; omega)

theorem decode_ok (m x y : ℕ) (hx : x<2^m) (hy : y<2^m) :
    (run decode (m,x,y)).OK (fields x y) (148*m+7) (2^m+m+4) :=
  ((recurse_ok m x y hx hy).pay (t:=1) (by omega : m ≤ 2^m+m+4)).mono (by omega) le_rfl

abbrev Classified := p w Decoded
abbrev PostInput := p (p w w) Decoded

def count : Prog false PostInput w := .comp counts (.atom .fst)
def bad : Prog false PostInput w :=
  .ifz (op .lt count (.comp (.atom .fst) (.atom .fst)))
    (op .lt (.comp (.atom .fst) (.atom .snd)) count) (.atom (.lit 1))
def classify : Prog false PostInput Classified :=
  .fork bad (.fork (.comp (.atom .snd) (.atom .fst))
    (.fork count (op .mod (.comp counts (.atom .snd)) (.atom (.lit 2)))))

/-- The flag, node address, multiplier/window table index, and sign bit used
at a single entry of the Python repair decoder. -/
def address (lo hi x y : ℕ) : Classified.T :=
  (if weight x < lo ∨ hi < weight x then 1 else 0,
    x ^^^ y, weight x, weight (x ^^^ y) % 2)

theorem classify_ok (lo hi x y cap : ℕ) (hc : 2 ≤ cap) :
    (run classify ((lo,hi),fields x y)).OK (address lo hi x y) 60 cap := by
  by_cases hl : weight x < lo <;> by_cases hh : hi < weight x <;>
    refine ⟨?_,?_,?_,?_⟩ <;> simp [classify,bad,count,counts,op,fields,address,Code.run,
      Atom.run,NOp.run,Bill.pass,Bill.pay,Bill.one,Bill.word,hl,hh] <;> omega

abbrev BatchInput := p (p w w) (p (p w w) (a w))
abbrev BatchRow := p BatchInput w

def bounds : Prog false BatchRow (p w w) := .comp (.atom .fst) (.atom .fst)
def data : Prog false BatchRow (p (p w w) (a w)) := .comp (.atom .fst) (.atom .snd)
def params : Prog false BatchRow (p w w) := .comp data (.atom .fst)
def offset : Prog false BatchRow w :=
  .comp (.fork (.comp data (.atom .snd)) (.atom .snd)) (.atom .look)
def args : Prog false BatchRow (p w XY) :=
  .fork (.comp params (.atom .fst)) (.fork offset (.comp params (.atom .snd)))
def row : Prog false BatchRow Classified :=
  .comp (.fork bounds (.comp args decode)) classify
def length : Prog false BatchInput w := .comp (.atom .snd) (.comp (.atom .snd) (.atom .len))

/-- Decode the supplied sparse offsets in their input order, including an empty bank.
Input layout is ((windowLow, windowHigh), (width, frequencyMask), offsets). -/
def table : Prog false BatchInput (a Classified) := .tab length row

theorem table_ok (lo hi m y : ℕ) (xs : Tape ℕ) (hy : y<2^m)
    (hx : ∀ i < xs.len, xs.look i 0 < 2^m) :
    (run table ((lo,hi),(m,y),xs)).OK
      (Tape.tab xs.len fun i => address lo hi (xs.look i 0) y)
      (160*(m+1)*(xs.len+1)) (2^m+m+xs.len+4) := by
  let cap := 2^m+m+xs.len+4
  let input : BatchInput.T := ((lo,hi),(m,y),xs)
  have hr (i : ℕ) (hi : i < xs.len) : (run row (input,i)).OK
      (address lo input.1.2 (xs.look i 0) y) (148*m+120) cap := by
    let x := xs.look i 0
    have ha : (run args (input,i)).OK (m,x,y) 34 cap := by
      refine ⟨rfl,?_,?_,?_⟩ <;> norm_num [args,offset,params,data,Code.run,Atom.run,Bill.one,
        Bill.word,Bill.pass,Bill.pay]
    have hd := (decode_ok m x y (hx i hi) hy).mono le_rfl (show 2^m+m+4 ≤ cap by dsimp [cap]; omega)
    have hdec := (ha.pass (f := run decode) hd).pay (t:=1) (Nat.zero_le cap)
    have hb : (run bounds (input,i)).OK input.1 3 cap := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [bounds,Code.run,Atom.run,Bill.pass,Bill.pay,Bill.one]
    have hp := hb.pass (f := fun p => (run (.comp args decode) (input,i)).pass
      (fun z => Bill.one (p,z))) (hdec.pass (Bill.one_ok (input.1,fields x y) cap))
    have hc := classify_ok lo input.1.2 x y cap (by dsimp [cap]; omega)
    exact ((hp.pass (f := run classify) hc).pay (t:=1) (Nat.zero_le cap)).mono (by omega) le_rfl
  have hl : (run length input).OK xs.len 5 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [length,input,Code.run,Atom.run,Bill.pass,Bill.pay,
      Bill.one,Bill.word,cap]
    omega
  have ht := Bill.tab_ok (fun _ => 148*m+120) xs.len cap Classified.blank (by dsimp [cap]; omega) hr
  apply ((hl.pass ht).pay (t:=1) (Nat.zero_le cap)).mono _ le_rfl
  simp
  nlinarith

def double : Prog false (p w (p w w)) w :=
  op .mul (.comp (.atom .snd) (.atom .snd)) (.atom (.lit 2))

def span : Prog false w w := .loop (.atom .id) (.atom (.lit 1)) double
def offsets : Prog false w (a w) := .tab span (.atom .snd)

theorem offsets_ok (m : ℕ) : (run offsets m).OK (Tape.tab (2^m) id)
    (12*m+6*2^m+8) (2^m+m+4) := by
  let cap : ℕ := 2^m+m+4
  let f (i z : ℕ) := run double (m,i,z)
  have hb (i : ℕ) (hi : i < m) : (f i (2^i)).OK (2^(i+1)) 9 cap := by
    have hp : 2^(i+1) ≤ 2^m := Nat.pow_le_pow_right (by decide) hi
    rw [pow_succ] at hp
    refine ⟨?_,?_,?_,?_⟩ <;> simp [f,double,op,Code.run,Atom.run,NOp.run,Bill.pass,Bill.pay,
      Bill.word,Bill.one,pow_succ,cap]
    omega
  have hmcap : m ≤ cap := (Nat.le_add_left m _).trans (Nat.le_add_right _ 4)
  have hs := Bill.native_steps_ok (v := fun i : ℕ => (2:ℕ)^i) (f:=f) (fun _ => 9) m cap hmcap hb
  have hone : 1 ≤ cap := (show 1 ≤ 4 by decide).trans (Nat.le_add_left 4 _)
  have hi : (Bill.word 1).OK (2^0) 1 cap := Bill.word_ok hone
  have hl := ((Bill.one_ok m cap).pass (f := fun n => (Bill.word 1).pass
    (fun z => Bill.steps z f n)) (hi.pass hs)).pay (t:=1) (Nat.zero_le cap)
  have ht := Bill.tab_ok (v:=id) (f := fun i => Bill.one i) (fun _ => 1) (2^m) cap 0
    (by dsimp [cap]; omega) (fun i _ => Bill.one_ok i cap)
  apply ((hl.pass (f := fun n => Bill.tab n 0 (fun i => Bill.one i)) ht).pay (t:=1) (Nat.zero_le cap)).mono _ le_rfl
  simp
  omega

abbrev ScanInput := p (p w w) (p w w)
def width : Prog false ScanInput w := .comp (.atom .snd) (.atom .fst)

/-- Classify every numeric offset in ascending order from the window, width and mask. -/
def scan : Prog false ScanInput (a Classified) :=
  .comp (.fork (.atom .fst) (.fork (.atom .snd) (.comp width offsets))) table

theorem scan_ok (lo hi m y : ℕ) (hy : y<2^m) :
    (run scan ((lo,hi),m,y)).OK (Tape.tab (2^m) fun i => address lo hi i y)
      (192*(m+1)*(2^m+1)) (2*2^m+m+4) := by
  let input : ScanInput.T := ((lo,hi),m,y)
  let cap := 2*2^m+m+4
  let xs := Tape.tab (2^m) id
  have hbound : 2^m+m+4 ≤ cap := by dsimp [cap]; omega
  have hw : (run width input).OK m 3 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [width,Code.run,Atom.run,Bill.pass,Bill.pay,Bill.one]
  have ho := (hw.pass (f := run offsets) ((offsets_ok m).mono le_rfl hbound)).pay (t:=1) (Nat.zero_le cap)
  have hp := (Bill.one_ok (m,y) cap).pass (f := fun z =>
    (run (.comp width offsets) input).pass (fun xs => Bill.one (z,xs)))
    (ho.pass (Bill.one_ok ((m,y),xs) cap))
  have hq := (Bill.one_ok (lo,hi) cap).pass (f := fun p =>
    (run (.fork (.atom .snd) (.comp width offsets)) input).pass (fun z => Bill.one (p,z)))
    (hp.pass (Bill.one_ok ((lo,hi),(m,y),xs) cap))
  have hxs : ∀ i < xs.len, xs.look i 0 < 2^m := by
    intro i hi
    rw [Tape.look_of_lt xs 0 hi]
    exact hi
  have ht := (table_ok lo hi m y xs hy hxs).mono le_rfl
    (show 2^m+m+xs.len+4 ≤ cap by dsimp [xs,cap]; omega)
  have hf := (hq.pass (f:=run table) ht).pay (t:=1) (Nat.zero_le cap)
  have he : (Tape.tab xs.len fun i => address lo hi (xs.look i 0) y) =
      (Tape.tab (2^m) fun i => address lo hi i y) := by
    refine Tape.ext_look ?_ Classified.blank ?_
    · rfl
    intro i h
    change i < 2^m at h
    simp [xs,Tape.look_tab,h]
  rw [he] at hf
  apply hf.mono _ le_rfl
  dsimp [xs]
  nlinarith

end
end AdaptiveDFT.NewtonFrequencyDecodeRAM


