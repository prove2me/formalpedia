-- Prove2me | Definitions.hex_5f.hex_f0.Def_DSubmissionAdaptiveNativeLinearBundleAxesRAM
-- name    : DSubmissionAdaptiveNativeLinearBundleAxesRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T17:06:50.690076+00:00
-- url     : https://prove2.me/theorems/5ff08b13-7d20-5976-89af-7566902be10b
-- title:
--   D module Submission.AdaptiveNative.LinearBundleAxesRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_bc.hex_27.Def_DSubmissionAdaptiveNativeLinearBundleRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Numeric construction of the charged and free bundle masks

Both halves use the same coordinates. A free endpoint selects an interval
of auxiliary coordinates. A charged common transform also selects one
distinguished query coordinate in each half.
-/

namespace AdaptiveDFT.LinearBundleAxesRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open LinearBundleRAM AdaptiveAxisPassRAM
noncomputable section

abbrev Args := p (p w w) (p w w)
abbrev Row := p Args w

def op {t : Ty} (f : NOp) (x y : Prog false t w) := Code.comp (.fork x y) (.atom (.int f))
def half : Prog false Args w := .comp (.atom .fst) (.atom .fst)
def localAxis : Prog false Row w := op .mod (.atom .snd) (.comp (.atom .fst) half)
def start : Prog false Row w := .comp (.comp (.atom .fst) (.atom .fst)) (.atom .snd)
def width : Prog false Row w := .comp (.comp (.atom .fst) (.atom .snd)) (.atom .fst)
def extra : Prog false Row w := .comp (.comp (.atom .fst) (.atom .snd)) (.atom .snd)
def entry : Prog false Row w :=
  let one : Prog false Row w := .atom (.lit 1)
  let auxiliary := op .mul (op .sub one (op .lt localAxis start))
    (op .lt localAxis (op .add start width))
  let query := op .sub one (op .add (op .lt localAxis extra) (op .lt extra localAxis))
  op .add auxiliary query

/-- Pass the half-width as the extra index to omit the distinguished coordinate. -/
def build : Prog false Args (a w) := .tab (op .mul (.atom (.lit 2)) half) entry

def flag (m h q j : ℕ) : ℕ :=
  (1 - (if j < m then 1 else 0)) * (if j < m+h then 1 else 0) +
    (1 - ((if j < q then 1 else 0) + (if q < j then 1 else 0)))

theorem flag_on (m h q j : ℕ) : flag m h q j ≠ 0 ↔ (m ≤ j ∧ j < m+h) ∨ j=q := by
  unfold flag
  split_ifs <;> omega

def table (H m h q : ℕ) := Tape.tab (2*H) fun i => flag m h q (i%H)

set_option maxHeartbeats 1600000 in
theorem build_ok (H m h q : ℕ) (hspan : m+h ≤ H) :
    (run build ((H,m),h,q)).OK (table H m h q) (250*(2*H+1)) (2*H+4) := by
  let x : Args.T := ((H,m),h,q)
  have hr (i : ℕ) (hi : i < 2*H) :
      (entry.run () (x,i)).OK (flag m h q (i%H)) 235 (2*H+4) := by
    have hrem := Nat.mod_le i H
    refine ⟨rfl,?_,?_,?_⟩ <;>
      simp only [x,entry,localAxis,extra,width,start,half,op,Code.run,Atom.run,
        NOp.run,Bill.one,Bill.word,Bill.pay,Bill.pass,max_le_iff,and_true]
    · decide
    · split_ifs <;> omega
  have hv := Bill.tab_ok (fun _ => 235) (2*H) (2*H+4) 0 (by omega) hr
  have hl : ((op .mul (.atom (.lit 2)) half).run () x).OK (2*H) 9 (2*H+4) := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [x,op,half,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay]
  exact ((hl.pass hv).pay (t:=1) (Nat.zero_le _)).mono (by simp; omega) le_rfl

theorem twoHalves (H : ℕ) (D : Finset ℕ) (hD : D ⊆ range H) :
    ((range (2*H)).filter fun i => i%H ∈ D).card = 2*D.card := by
  have one : (∑ j ∈ range H, if j%H ∈ D then 1 else 0 : ℕ) = D.card := by
    calc
      _ = ∑ j ∈ range H, if j ∈ D then 1 else 0 := by
        exact sum_congr rfl fun j hj => by rw [Nat.mod_eq_of_lt (mem_range.mp hj)]
      _ = D.card := by rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hD]; rfl
  rw [card_filter,two_mul,sum_range_add]
  simp only [Nat.add_mod_left,one,two_mul]

theorem count (H m h q : ℕ) (D : Finset ℕ) (hD : D ⊆ range H)
    (hd : ∀ j < H, j ∈ D ↔ (m ≤ j ∧ j < m+h) ∨ j=q) (hp : 0 < H) :
    (axes (table H m h q)).card = 2*D.card := by
  rw [←twoHalves H D hD]
  apply congrArg Finset.card
  ext i
  change i ∈ (range (2*H)).filter (fun j => (table H m h q).look j 0 ≠ 0) ↔ _
  rw [mem_filter,mem_filter,mem_range]
  apply and_congr_right
  intro hi
  rw [table,Tape.look_tab,if_pos hi,flag_on,hd _ (Nat.mod_lt i hp)]

/-- A free endpoint chart of dimension h selects 2h axes. -/
theorem auxiliary_axes {H m h : ℕ} (hp : 0 < H) (hspan : m+h ≤ H) :
    (axes (table H m h H)).card = 2*h := by
  let D := Ico m (m+h)
  have hc := count H m h H D (fun a ha => mem_range.mpr ((mem_Ico.mp ha).2.trans_le hspan))
    (fun j hj => by simp [D,ne_of_lt hj]) hp
  simpa [D] using hc

/-- A charged common chart with d-1 auxiliary axes per half and a distinct
query coordinate selects exactly 2d axes. -/
theorem charged_axes {H m h q : ℕ} (hq : q < m) (hspan : m+h ≤ H) :
    (axes (table H m h q)).card = 2*(h+1) := by
  let D := insert q (Ico m (m+h))
  have hc := count H m h q D (fun a ha => by
    rcases mem_insert.mp ha with rfl | hx
    · exact mem_range.mpr (by omega)
    · exact mem_range.mpr ((mem_Ico.mp hx).2.trans_le hspan))
    (fun j hj => by simp [D,or_comm]) (by omega)
  simpa [D,show q ∉ Ico m (m+h) from fun hi => by have := (mem_Ico.mp hi).1; omega] using hc

abbrev RouteInput := p Args (p w Signal)

def bits : Prog false RouteInput w := op .mul (.comp (.atom .snd) (.atom .fst))
  (op .mul (.atom (.lit 2)) (.comp (.atom .fst) half))

/-- Numeric router entry point. The bit mask and physical bit count come
from the half width, selector interval, distinguished axis, and columns. -/
def route : Code false ChildPort RouteInput Signal :=
  .comp (.fork (.fork (.comp (.atom .fst) (.importClosed build)) (.importClosed bits))
    (.comp (.atom .snd) (.atom .snd))) bundle

theorem route_ok (handler : Handler ChildPort) (H m h q f cap : ℕ) (v : Tape ℂ)
    (hH : 0 < H) (hspan : m+h ≤ H) (hlen : v.len = 2^(f*(2*H)))
    (hcap : v.len+2*H+4 ≤ cap) :
    let a := table H m h q
    let u := (bitOffsets (selected a) (f*(2*H)),v)
    (∀ b < childCount a f, (children handler u b).valid ∧ (children handler u b).peak ≤ cap) →
    (route.run handler (((H,m),h,q),f,v)).OK
      (if f*(axes a).card = 0 then v else Tape.sow v.len v.len 0 (written handler u))
      (1350*(v.len+1)+250*(2*H+1)+50+
        ∑ b ∈ range (childCount a f), (children handler u b).work) cap := by
  intro a u hc
  let x : RouteInput.T := (((H,m),h,q),f,v)
  have hbits : f*(2*H) ≤ cap := (Nat.lt_two_pow_self (n:=f*(2*H))).le.trans (by omega)
  have hsize : (run bits x).OK (f*(2*H)) 25 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [bits,half,op,x,Code.run,Atom.run,NOp.run,
      Bill.word,Bill.one,Bill.pay,Bill.pass]
    omega
  have hs := hsize.pay (t:=1) (Nat.zero_le cap)
  have hb := (build_ok H m h q hspan).mono le_rfl (show _ ≤ cap by omega)
  have hg := ((Bill.one_ok ((H,m),h,q) cap).pass (f:=fun y => (run build y).pay 1 0)
    (hb.pay (t:=1) (Nat.zero_le cap))).pay (t:=1) (Nat.zero_le cap)
  have hpair := hg.pass (f:=fun t => ((run bits x).pay 1 0).pass (fun n => Bill.one (t,n)))
    (hs.pass (Bill.one_ok (a,f*(2*H)) cap))
  have hx : ((Code.comp (.atom .snd) (.atom .snd) : Code false ChildPort RouteInput Signal).run
      handler x).OK v 3 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [x,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one]
  let getData := (Code.comp (.atom .snd) (.atom .snd) : Code false ChildPort RouteInput Signal).run handler x
  have ha := hpair.pass (f:=fun pair => getData.pass (fun data => Bill.one (pair,data)))
    (hx.pass (Bill.one_ok ((a,f*(2*H)),v) cap))
  have hr := bundle_ok handler a f cap v (by change 0 < 2*H; omega) hlen (by omega)
    (by change 2*H ≤ cap; omega) hc
  exact ((ha.pass (f:=bundle.run handler) hr).pay (t:=1) (Nat.zero_le cap)).mono (by dsimp only [u,a,table,Tape.len_tab]; omega) le_rfl

/-- Closed-form child widths for the two endpoint types visited by the router. -/
theorem auxiliary_child {H m h : ℕ} (hp : 0 < H) (hspan : m+h ≤ H) (f b : ℕ) (v : Tape ℂ) :
    (gathered (bitOffsets (selected (table H m h H)) (f*(2*H)),v) b).len = 2^(f*(2*h)) := by
  rw [←auxiliary_axes hp hspan]
  exact childWidth _ _ _ _ (by change 0 < 2*H; omega)

theorem charged_child {H m h q : ℕ} (hq : q < m) (hspan : m+h ≤ H) (f b : ℕ) (v : Tape ℂ) :
    (gathered (bitOffsets (selected (table H m h q)) (f*(2*H)),v) b).len = 2^(f*(2*(h+1))) := by
  rw [←charged_axes hq hspan]
  exact childWidth _ _ _ _ (by change 0 < 2*H; omega)


end
end AdaptiveDFT.LinearBundleAxesRAM


