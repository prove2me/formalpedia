-- Prove2me | Definitions.hex_ab.hex_d3.Def_DSubmissionAdaptiveNativeMiddleGaugeTableRAM
-- name    : DSubmissionAdaptiveNativeMiddleGaugeTableRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T18:48:44.730116+00:00
-- url     : https://prove2.me/theorems/abd3d324-44e1-5ba6-81c3-044b26b45c50
-- title:
--   D module Submission.AdaptiveNative.MiddleGaugeTableRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_42.hex_d3.Def_DSubmissionAdaptiveNativeAdaptiveSignedRoutingRAM
import Definitions.hex_49.hex_e6.Def_DSubmissionAdaptiveNativeMiddleGaugeReadoutRAM
import Mathlib.Data.Nat.BitIndices

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Generating the middle-layer swap gauge

At half-width H the digit address x+2^H y is sent to y+2^H x, with
sign equal to the parity of the set bits shared by x and y. A doubling
pass reads one prior entry for the two right-shifted halves. -/

namespace AdaptiveDFT.MiddleGaugeTableRAM

open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveSignedRoutingRAM (Cell liftColumns bounded injectiveAddress)
noncomputable section

abbrev Gauge := a Cell
abbrev Pair := p w w
abbrev State := p w Gauge
abbrev Arena := p w State
abbrev Packet := p (p w State) Pair

def op {t : Ty} (n : NOp) (x y : Prog false t w) := Code.comp (.fork x y) (.atom (.int n))
def fst {s x y : Ty} (g : Prog false s (p x y)) := g.comp (.atom .fst)
def snd {s x y : Ty} (g : Prog false s (p x y)) := g.comp (.atom .snd)
def get {s t : Ty} (g : Prog false s (a t)) (i : Prog false s w) := (g.fork i).comp (.atom .look)
theorem seq {s t u : Ty} {f : Prog false s t} {g : Prog false t u} {x : s.T} {y : t.T} {z : u.T}
    {k l P : ℕ} (hf : (run f x).OK y k P) (hg : (run g y).OK z l P) :
    (run (f.comp g) x).OK z (k+l+1) P := (hf.pass hg).pay (Nat.zero_le P)
theorem pair {s t u : Ty} {f : Prog false s t} {g : Prog false s u} {x : s.T} {y : t.T} {z : u.T}
    {k l P : ℕ} (hf : (run f x).OK y k P) (hg : (run g x).OK z l P) :
    (run (f.fork g) x).OK (y,z) (k+(l+1)) P := hf.pass (hg.pass (Bill.one_ok _ _))

def parity (x y : ℕ) := (x &&& y).bitIndices.length % 2

theorem weight_step (n : ℕ) : n.bitIndices.length = (n/2).bitIndices.length+n%2 := by
  rcases Nat.mod_two_eq_zero_or_one n with h|h
  · have he : n=2*(n/2) := by omega
    conv_lhs => rw [he]
    simp [h]
  · have he : n=2*(n/2)+1 := by omega
    conv_lhs => rw [he]
    simp [h]

theorem parity_step (x y : ℕ) : parity x y = (parity (x/2) (y/2) + x%2*(y%2))%2 := by
  have hb : (x &&& y)%2 = x%2*(y%2) := by
    calc _ = if x%2=1 ∧ y%2=1 then 1 else 0 := by
           split
           · exact Nat.and_mod_two_eq_one.mpr ‹_›
           · exact (Nat.mod_two_eq_zero_or_one _).resolve_right (fun hh => ‹¬ _› (Nat.and_mod_two_eq_one.mp hh))
         _ = _ := by
           rcases Nat.mod_two_eq_zero_or_one x with h1|h1 <;> rcases Nat.mod_two_eq_zero_or_one y with h2|h2 <;> simp [h1,h2]
  unfold parity
  rw [weight_step (x &&& y),Nat.and_div_two,hb,Nat.mod_add_mod]

def digit (B i : ℕ) := (i/B+B*(i%B),parity (i%B) (i/B))
def volume (H : ℕ) := (2^H)*(2^H)
def digits (H : ℕ) := Tape.tab (volume H) (digit (2^H))
def table (H f : ℕ) := liftColumns (digits H) f

theorem pack_lt {B x y : ℕ} (hx : x<B) (hy : y<B) : x+B*y<B*B := by
  have hm := Nat.mul_le_mul_left B (show y+1≤B by omega)
  rw [Nat.mul_add, Nat.mul_one] at hm
  omega
theorem unpack_mod {B x : ℕ} (y : ℕ) (hx : x<B) : (x+B*y)%B = x := by simp [Nat.mod_eq_of_lt hx]
theorem unpack_div {B x : ℕ} (y : ℕ) (hx : x<B) : (x+B*y)/B = y := by
  have hb : 0<B := by omega
  simp [Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt hx]

theorem digit_at {H x y : ℕ} (hx : x<2^H) (hy : y<2^H) :
    (digits H).look (x+2^H*y) (0,0) = (y+2^H*x,parity x y) := by
  simp [digits,Tape.look_tab,volume,pack_lt hx hy,digit,unpack_mod _ hx,unpack_div _ hx]

theorem digit_bounded (H : ℕ) : bounded (digits H) := by
  intro i hi
  change i<2^H*2^H at hi
  have hx := Nat.mod_lt i (by positivity : 0<2^H)
  have hy := (Nat.div_lt_iff_lt_mul (by positivity : 0<2^H)).mpr hi
  simp only [digits,Tape.look_tab,volume,if_pos hi,digit,Tape.len_tab]
  exact ⟨pack_lt hy hx,Nat.mod_lt _ (by decide)⟩

theorem digit_involutive (H i : ℕ) (hi : i<volume H) :
    (digits H).look ((digits H).look i (0,0)).1 (0,0) = (i,((digits H).look i (0,0)).2) := by
  have hx := Nat.mod_lt i (by positivity : 0<2^H)
  have hy := (Nat.div_lt_iff_lt_mul (by positivity : 0<2^H)).mpr hi
  have he := digit_at hy hx
  simp only [digits,Tape.look_tab,if_pos hi,digit]
  change (if i/2^H+2^H*(i%2^H)<volume H then digit (2^H) (i/2^H+2^H*(i%2^H)) else (0,0)) = _
  rw [if_pos (show i/2^H+2^H*(i%2^H)<volume H from pack_lt hy hx)]
  simp [digit,unpack_mod _ hy,unpack_div _ hy,Nat.mod_add_div,parity,Nat.and_comm]

theorem digit_injective (H : ℕ) : injectiveAddress (digits H) := by
  intro i hi j hj he
  have ha := congrArg Prod.fst (digit_involutive H i hi)
  have hb := congrArg Prod.fst (digit_involutive H j hj)
  rw [he] at ha
  exact ha.symm.trans hb

def packet : Prog false (p Arena w) Packet :=
  let B := fst (.atom .fst)
  .fork (.atom .fst) (.fork (op .mod (.atom .snd) B) (op .div (.atom .snd) B))
def x : Prog false Packet w := fst (.atom .snd)
def y : Prog false Packet w := snd (.atom .snd)
def nextWidth : Prog false Packet w := fst (.atom .fst)
def oldWidth : Prog false Packet w := fst (snd (.atom .fst))
def prior : Prog false Packet Gauge := snd (snd (.atom .fst))
def twoOp (f : NOp) (v : Prog false Packet w) := op f v (.atom (.lit 2))
def entry : Prog false Packet Cell :=
  let target := op .add y (op .mul nextWidth x)
  let oldIndex := op .add (twoOp .div x) (op .mul oldWidth (twoOp .div y))
  let low := op .mul (twoOp .mod x) (twoOp .mod y)
  .fork target (twoOp .mod (op .add (snd (get prior oldIndex)) low))
def cell : Prog false (p Arena w) Cell := packet.comp entry
def extend : Prog false Arena State :=
  .fork (.atom .fst) (.tab (op .mul (.atom .fst) (.atom .fst)) cell)
def double : Prog false State State :=
  .comp (.fork (op .mul (.atom .fst) (.atom (.lit 2))) (.atom .id)) extend

set_option maxHeartbeats 1200000 in
theorem entry_ok (N B x0 y0 P : ℕ) (G : Tape Cell.T)
    (hlook : G.look (x0/2+B*(y0/2)) (0,0) = (y0/2+B*(x0/2),parity (x0/2) (y0/2)))
    (ht : y0+N*x0 ≤ P) (hi : x0/2+B*(y0/2) ≤ P) (hc : 4≤P) :
    (run entry ((N,B,G),x0,y0)).OK (y0+N*x0,parity x0 y0) 140 P := by
  have hlow : x0%2*(y0%2)≤1 := by
    rcases Nat.mod_two_eq_zero_or_one x0 with hh|hh <;> rcases Nat.mod_two_eq_zero_or_one y0 with hh'|hh' <;> simp [hh,hh']
  have hp : parity (x0/2) (y0/2)<2 := Nat.mod_lt _ (by decide)
  have hx := Nat.mod_lt x0 (by decide : 0<2)
  have hy := Nat.mod_lt y0 (by decide : 0<2)
  refine ⟨?_,?_,?_,?_⟩ <;> simp [entry,nextWidth,oldWidth,prior,x,y,twoOp,op,get,fst,snd,Code.run,Atom.run,NOp.run,Bill.word,Bill.one,Bill.pay,Bill.pass,Ty.blank,hlook]
  · exact (parity_step x0 y0).symm
  · omega

theorem extend_ok (H : ℕ) :
    (run double (2^H,digits H)).OK (2^(H+1),digits (H+1)) (200*(volume (H+1)+1)) (volume (H+1)+4) := by
  let B := 2^H
  let N := B*2
  let P := volume (H+1)+4
  have hN : 0<N := by dsimp [N,B]; positivity
  have hB : 0<B := by dsimp [B]; positivity
  have hbound : N≤N*N := Nat.le_mul_of_pos_right _ hN
  have hvol : volume (H+1)=N*N := by simp [N,B,volume,pow_succ]
  have hn : N=2^(H+1) := by simp [N,B,pow_succ]
  let A : Arena.T := (N,B,digits H)
  have hcell (i : ℕ) (hi : i<N*N) : (run cell (A,i)).OK (digit N i) 180 P := by
    let x0 := i%N
    let y0 := i/N
    have hx : x0<N := Nat.mod_lt _ hN
    have hy : y0<N := (Nat.div_lt_iff_lt_mul hN).mpr hi
    have hxx : x0/2<B := by dsimp [N] at hx; omega
    have hyy : y0/2<B := by dsimp [N] at hy; omega
    have ha := pack_lt hy hx
    have hi' := pack_lt hxx hyy
    have hB2 : B*B≤N*N := Nat.mul_le_mul (by dsimp [N]; omega) (by dsimp [N]; omega)
    have hp : (run packet (A,i)).OK (A,x0,y0) 22 P := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [packet,fst,op,A,Code.run,Atom.run,NOp.run,Bill.word,Bill.one,Bill.pay,Bill.pass,P,hvol]
      omega
    have hlook : (digits H).look (x0/2+B*(y0/2)) (0,0) = (y0/2+B*(x0/2),parity (x0/2) (y0/2)) :=
      digit_at hxx hyy
    have he := entry_ok N B x0 y0 P (digits H) hlook (by dsimp [P]; omega) (by dsimp [P]; omega) (by dsimp [P]; omega)
    exact (seq hp he).mono (by omega) le_rfl
  have hl : (run (op .mul (.atom .fst) (.atom .fst) : Prog false Arena w) A).OK (N*N) 5 P := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [op,A,Code.run,Atom.run,NOp.run,Bill.word,Bill.one,Bill.pay,Bill.pass,P,hvol]
  have tab := ((hl.pass (f:=fun n => Bill.tab n ((0,0):ℕ×ℕ) (fun i => run cell (A,i)))
    (Bill.tab_ok (fun _ => 180) (N*N) P ((0,0):ℕ×ℕ) (by dsimp [P]; omega) hcell)).pay (t:=1) (Nat.zero_le P))
  have hnread : (run (.atom .fst : Prog false Arena w) A).OK N 1 P := Bill.one_ok _ _
  have init : (run (.fork (op .mul (.atom .fst) (.atom (.lit 2))) (.atom .id) : Prog false State Arena) (B,digits H)).OK A 10 P := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [op,Code.run,Atom.run,NOp.run,Bill.word,Bill.one,Bill.pay,Bill.pass,P,hvol]
    change B*2 ≤ P
    exact hbound.trans (by dsimp [P]; omega)
  have hh := seq init (pair (g:=.tab (op .mul (.atom .fst) (.atom .fst)) cell) hnread tab)
  apply hh.mono _ le_rfl
  simp [hvol]; omega

def singleton {t : Ty} : Prog false t Gauge :=
  .tab (.atom (.lit 1)) (.fork (.atom (.lit 0)) (.atom (.lit 0)))
def identityTable := Tape.tab 1 fun _ => ((0,0):ℕ×ℕ)

theorem singleton_ok {t : Ty} (v : t.T) (cap : ℕ) (hc : 1≤cap) :
    (run singleton v).OK identityTable 12 cap := by
  have hrow (i : ℕ) (_ : i<1) : (run (.fork (.atom (.lit 0)) (.atom (.lit 0)) : Prog false (p t w) Cell) (v,i)).OK ((0,0):ℕ×ℕ) 3 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [Code.run,Atom.run,Bill.word,Bill.one,Bill.pass]
  have ht := Bill.tab_ok (fun _ => 3) 1 cap ((0,0):ℕ×ℕ) hc hrow
  exact (((Bill.word_ok hc).pass (f:=fun n => Bill.tab n ((0,0):ℕ×ℕ)
    (fun i => run (.fork (.atom (.lit 0)) (.atom (.lit 0)) : Prog false (p t w) Cell) (v,i))) ht).pay (t:=1) (Nat.zero_le cap)).mono (by simp) le_rfl

theorem digits_zero : digits 0=identityTable := by
  apply Tape.ext_look (a:=digits 0) (b:=identityTable) rfl (0,0)
  intro i hi
  change i<1 at hi
  have he : i=0 := by omega
  subst i
  rfl

def initialTable : Prog false w State := .fork (.atom (.lit 1)) singleton
def loopBody : Prog false (p w (p w State)) State := .comp (snd (.atom .snd)) double

/-- Build the entire single-digit chart, including the doubling stage for each bit. -/
def build : Prog false w Gauge := .comp (.loop (.atom .id) initialTable loopBody) (.atom .snd)

theorem vol_succ (H : ℕ) : volume (H+1)=4*volume H := by unfold volume; rw [pow_succ]; ring
theorem volume_pos (H : ℕ) : 0<volume H := by unfold volume; positivity
theorem volume_mono {i k : ℕ} (hi : i≤k) : volume i≤volume k := by
  unfold volume
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hi) (Nat.pow_le_pow_right (by decide) hi)

theorem sum_work (k : ℕ) : (∑ i ∈ range k,(200*(volume (i+1)+1)+4+1)) ≤ 700*volume k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,vol_succ]
    have hv := volume_pos k
    omega

theorem build_ok (H : ℕ) :
    (run build H).OK (digits H) (720*(volume H+1)) (volume H+4) := by
  let cap := volume H+4
  let state (k : ℕ) : State.T := (2^k,digits k)
  let body (i : ℕ) (s : State.T) := run loopBody (H,(i,s))
  have hvol : H ≤ volume H := (Nat.lt_two_pow_self (n:=H)).le.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hstep (i : ℕ) (hi : i<H) : (body i (state i)).OK (state (i+1)) (200*(volume (i+1)+1)+4) cap := by
    have hs : (run (snd (.atom .snd) : Prog false (p w (p w State)) State) (H,i,state i)).OK (state i) 3 cap := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [snd,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
    exact (seq hs ((extend_ok i).mono le_rfl ((Nat.add_le_add_right (volume_mono (show i+1≤H from hi)) 4)))).mono (by omega) le_rfl
  have hs := Bill.native_steps_ok (v:=state) (f:=body) (fun i => 200*(volume (i+1)+1)+4) H cap (by dsimp [cap]; omega) hstep
  have hinit : (run initialTable H).OK (state 0) 14 cap := by
    have h1 : (run (.atom (.lit 1) : Prog false w w) H).OK 1 1 cap := Bill.word_ok (by dsimp [cap]; omega)
    simpa only [initialTable,state,pow_zero,digits_zero] using pair (g:=singleton (t:=w)) h1 (singleton_ok (t:=w) H cap (by dsimp [cap]; omega))
  have hc : (run (.atom .id : Prog false w w) H).OK H 1 cap := Bill.one_ok _ _
  have hl := (hc.pass (f:=fun n => (run initialTable H).pass (fun s => Bill.steps s body n))
    (hinit.pass (f:=fun s => Bill.steps s body H) hs)).pay (t:=1) (Nat.zero_le cap)
  have hp : (run (.atom .snd : Prog false State Gauge) (state H)).OK (digits H) 1 cap := Bill.one_ok _ _
  exact (seq (f:=.loop (.atom .id) initialTable loopBody) hl hp).mono (by have hh:=sum_work H; omega) le_rfl

def normal : Prog false Pair Gauge :=
  .comp (.fork (.comp (.atom .fst) build) (.atom .snd)) AdaptiveSignedRoutingRAM.columns

/-- Both zero-width cases return the singleton identity without expanding any table. -/
def compile : Prog false Pair Gauge := .ifz (.atom .snd) singleton (.ifz (.atom .fst) singleton normal)

theorem table_len (H f : ℕ) : (table H f).len = 2^(2*H*f) := by
  rw [table,AdaptiveSignedRoutingRAM.liftColumns_len]
  change (2^H*2^H)^f = _
  rw [← pow_add,←pow_mul]
  ring_nf

theorem table_zero (f : ℕ) : table 0 f = identityTable := by
  induction f with
  | zero => rfl
  | succ k ih =>
    change Tape.tab ((digits 0).len*(table 0 k).len) (AdaptiveSignedRoutingRAM.liftSpec (digits 0) (table 0 k)) = _
    rw [digits_zero,ih]
    apply Tape.ext_look (a:=Tape.tab (identityTable.len*identityTable.len) (AdaptiveSignedRoutingRAM.liftSpec identityTable identityTable)) (b:=identityTable) rfl (0,0)
    intro i hi
    change i<1 at hi
    have he : i=0 := by omega
    subst i; rfl

theorem compile_ok (H f : ℕ) :
    (run compile (H,f)).OK (table H f) (1400*(2^(2*H*f)+1)) (2^(2*H*f)+4) := by
  let P := 2^(2*H*f)+4
  have hzero : 1≤P := by exact (show 1≤4 by decide).trans (Nat.le_add_left _ _)
  let u : Pair.T := (H,f)
  have hH : (run (.atom .fst : Prog false Pair w) u).OK H 1 P := Bill.one_ok _ _
  have hf : (run (.atom .snd : Prog false Pair w) u).OK f 1 P := Bill.one_ok _ _
  have hun := singleton_ok u P hzero
  by_cases f0 : f=0
  · subst f
    have hh := (hf.pass (f:=fun n => if n=0 then run singleton u else run (.ifz (.atom .fst) singleton normal) u)
      (by simpa using hun)).pay (t:=1) (Nat.zero_le P)
    exact hh.mono (by simp) le_rfl
  have hrest : (run (.ifz (.atom .fst) singleton normal) u).OK (table H f) (1350*(2^(2*H*f)+1)) P := by
    by_cases hz : H=0
    · subst H
      have hh := (hH.pass (f:=fun n => if n=0 then run singleton u else run normal u)
        (by simpa [table_zero] using hun)).pay (t:=1) (Nat.zero_le P)
      rw [table_zero]
      exact hh.mono (by simp) le_rfl
    have hv : (digits H).len^f=2^(2*H*f) := (AdaptiveSignedRoutingRAM.liftColumns_len (digits H) f).symm.trans (table_len H f)
    have hvl : volume H≤2^(2*H*f) := by
      rw [←hv]
      change volume H≤(volume H)^f
      simpa only [pow_one] using (Nat.pow_le_pow_right (volume_pos H) (show 1≤f by omega))
    have hc : 2≤(digits H).len := by
      have hz2 : 2≤2^H := by simpa using (Nat.pow_le_pow_right (by decide : 0<2) (show 1≤H by omega))
      exact hz2.trans (Nat.le_mul_of_pos_right _ (by positivity))
    have hb := (build_ok H).mono le_rfl (show _≤P by dsimp [P]; omega)
    have hg := pair (seq hH hb) hf
    have hl := (AdaptiveSignedRoutingRAM.columns_ok (digits H) hc (digit_bounded H) f)
    rw [hv] at hl
    have hn := seq hg hl
    have hh := (hH.pass (f:=fun n => if n=0 then run singleton u else run normal u)
      (by rw [if_neg hz]; exact hn)).pay (t:=1) (Nat.zero_le P)
    exact hh.mono (by omega) le_rfl
  exact ((hf.pass (f:=fun n => if n=0 then run singleton u else run (.ifz (.atom .fst) singleton normal) u)
    (by rw [if_neg f0]; exact hrest)).pay (t:=1) (Nat.zero_le P)).mono (by nlinarith [Nat.zero_le (2^(2*H*f))]) le_rfl

theorem table_bounded (H f : ℕ) : bounded (table H f) :=
  AdaptiveSignedRoutingRAM.liftColumns_bounded _ (volume_pos H) (digit_bounded H) f

theorem table_injective (H f : ℕ) : injectiveAddress (table H f) :=
  AdaptiveSignedRoutingRAM.liftColumns_injective _ (volume_pos H) (digit_bounded H) (digit_injective H) f

/-- Append one physical digit above the f low columns, in the exact address order of the router. -/
theorem lifted_digit (H f j i : ℕ) (hj : j<(digits H).len) (hi : i<(table H f).len) :
    let d := (digits H).look j (0,0)
    let low := (table H f).look i (0,0)
    (table H (f+1)).look (j*(table H f).len+i) (0,0) =
      (d.1*(table H f).len+low.1,(d.2+low.2)%2) := by
  intro d low
  let N := (table H f).len
  have hN : 0<N := by dsimp [N]; rw [table_len]; positivity
  have htotal : j*N+i < (digits H).len*N := by
    have hm := Nat.mul_le_mul_right N (show j+1≤(digits H).len by omega)
    rw [Nat.add_mul,Nat.one_mul] at hm
    change i<N at hi
    omega
  change (Tape.tab ((digits H).len*N) (AdaptiveSignedRoutingRAM.liftSpec (digits H) (table H f))).look (j*N+i) (0,0) = _
  rw [Tape.look_tab,if_pos htotal]
  simp only [AdaptiveSignedRoutingRAM.liftSpec]
  change ( ((digits H).look ((j*N+i)/N) (0,0)).1*N+((table H f).look ((j*N+i)%N) (0,0)).1,
    (((digits H).look ((j*N+i)/N) (0,0)).2+((table H f).look ((j*N+i)%N) (0,0)).2)%2) = _
  rw [Nat.mul_comm j, Nat.add_comm (N*j),unpack_mod _ hi,unpack_div _ hi]

/-- The lifted swap is itself an involution and the sign is unchanged on its two partners. -/
theorem table_involutive (H f : ℕ) (i : ℕ) (hi : i<(table H f).len) :
    (table H f).look ((table H f).look i (0,0)).1 (0,0) =
      (i,((table H f).look i (0,0)).2) := by
  induction f generalizing i with
  | zero =>
    have hz : i=0 := by change i<1 at hi; omega
    subst i; rfl
  | succ f ih =>
    let N := (table H f).len
    have hN : 0<N := by dsimp [N]; rw [table_len]; positivity
    let j := i/N
    let r := i%N
    have hj : j<(digits H).len := (Nat.div_lt_iff_lt_mul hN).mpr hi
    have hr : r<(table H f).len := Nat.mod_lt _ hN
    have hjoin : j*N+r=i := Nat.div_add_mod' i N
    let d := (digits H).look j (0,0)
    let l := (table H f).look r (0,0)
    have hval : (table H (f+1)).look i (0,0) = (d.1*N+l.1,(d.2+l.2)%2) := by
      have hh := lifted_digit H f j r hj hr
      change (table H (f+1)).look (j*N+r) (0,0) = _ at hh
      rw [hjoin] at hh
      exact hh
    rw [hval]
    change (table H (f+1)).look (d.1*N+l.1) (0,0) = _
    rw [lifted_digit H f d.1 l.1 ((digit_bounded H j hj).1) ((table_bounded H f r hr).1)]
    have hdi := digit_involutive H j hj
    have hlo := ih r hr
    change (digits H).look d.1 (0,0) = (j,d.2) at hdi
    change (table H f).look l.1 (0,0) = (r,l.2) at hlo
    rw [hdi,hlo]
    exact Prod.ext hjoin rfl

/-! ## Normalized readout with the physical gauge generated inside the program -/

open MiddleGradeInjectionRAM (Bank PortB Data coefficient)
open MiddleGradeTraversalRAM (traversal)
abbrev Source (cl : Paint) := p (p (p w Pair) (a w)) (Bank cl)
def gaugeArgs {cl : Paint} : Prog false (Source cl) Pair := snd (fst (.atom .fst))
def calibration {cl : Paint} : Prog false (Source cl) (MiddleGaugeReadoutRAM.Prepared cl) :=
  let Hf := gaugeArgs
  let p := snd (.atom .fst)
  let t := fst (fst (.atom .fst))
  .fork (.fork (.fork t (op .mul (fst Hf) (snd Hf))) (.fork p (.comp Hf compile))) (.atom .snd)

/-- The only physical index inputs are the dimensions and the middle-grade complement directory. -/
def normalized (cl : Paint) : Code false (PortB cl) (Source cl) (Bank cl) :=
  .comp (.importClosed calibration) (MiddleGaugeReadoutRAM.normalized cl)

theorem normalized_ok (cl : Paint) (route : Handler (PortB cl)) (t H f : ℕ) (P : Tape ℕ) (X Y : Data)
    (work cap : ℕ) (hc : 2^(2*H*f)+4≤cap)
    (h1 : X.len+P.len+(table H f).len+2≤cap) (h2 : Y.len+P.len+(table H f).len+2≤cap)
    (h3 : t+H*f+3≤cap)
    (ht : ((traversal cl).run route (t,MiddleGaugeReadoutRAM.image 0 1 P (table H f) X)).OK (coefficient t t,Y) work cap) :
    ((normalized cl).run route (((t,H,f),P),X)).OK
      (MiddleGaugeReadoutRAM.image 1 ((2:ℂ)^(H*f)/(t.factorial:ℂ)^2) P (table H f) Y)
      (work+250*(X.len+1)*(P.len+1)*((table H f).len+1)+250*(Y.len+1)*(P.len+1)*((table H f).len+1)
        +15*(H*f+1)+1400*(2^(2*H*f)+1)+205) cap := by
  let u : (Source cl).T := (((t,H,f),P),X)
  have hh : (run (gaugeArgs (cl:=cl)) u).OK (H,f) 5 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [gaugeArgs,fst,snd,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
  have hp : (run (snd (.atom .fst) : Prog false (Source cl) (a w)) u).OK P 3 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [snd,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
  have he : (run (.fork (fst (fst (.atom .fst))) (op .mul (fst gaugeArgs) (snd gaugeArgs)) :
      Prog false (Source cl) Pair) u).OK (t,H*f) 26 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [gaugeArgs,fst,snd,op,u,Code.run,Atom.run,NOp.run,Bill.word,Bill.one,Bill.pay,Bill.pass]
    omega
  have hx : (run (.atom .snd : Prog false (Source cl) (Bank cl)) u).OK X 1 cap := Bill.one_ok _ _
  have hcal := pair (pair he (pair hp (seq hh ((compile_ok H f).mono le_rfl hc)))) hx
  have ho := MiddleGaugeReadoutRAM.normalized_ok cl route t (H*f) P (table H f) X Y work cap h1 h2 h3 ht
  have hb := ((hcal.pay (t:=1) (Nat.zero_le cap)).pass (f:=(MiddleGaugeReadoutRAM.normalized cl).run route) ho).pay (t:=1) (Nat.zero_le cap)
  exact hb.mono (by omega) le_rfl

end
end AdaptiveDFT.MiddleGaugeTableRAM


