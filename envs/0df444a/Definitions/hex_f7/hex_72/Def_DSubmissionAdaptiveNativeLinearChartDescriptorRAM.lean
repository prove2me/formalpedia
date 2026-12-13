-- Prove2me | Definitions.hex_f7.hex_72.Def_DSubmissionAdaptiveNativeLinearChartDescriptorRAM
-- name    : DSubmissionAdaptiveNativeLinearChartDescriptorRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T18:58:01.204793+00:00
-- url     : https://prove2.me/theorems/f772275c-b40e-5187-9a3d-f063fb9b2df9
-- title:
--   D module Submission.AdaptiveNative.LinearChartDescriptorRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_7a.hex_ef.Def_DSubmissionAdaptiveNativeLinearPhysicalChartCorrectness

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Compact free-chart descriptors from canonical coordinates

The planner scans for the first nonzero endpoint coordinate outside the target
prefix. It packs the complete endpoint and the surviving covector columns,
omitting the prefix and the pivot, and emits the physical alignment arguments.
-/

namespace AdaptiveDFT.LinearChartDescriptorRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open LinearPhysicalChartsRAM (Layout Words)
open LinearPhysicalChartCorrectness (bit Encodes slot)
noncomputable section

abbrev Bits := a w
abbrev Pack := p w Bits
abbrev State := p w w
abbrev PackStep := p Pack (p w State)
def fst {s x y : Ty} (f : Prog false s (p x y)) := f.comp (.atom .fst)
def snd {s x y : Ty} (f : Prog false s (p x y)) := f.comp (.atom .snd)
def op {s : Ty} (f : NOp) (x y : Prog false s w) := (x.fork y).comp (.atom (.int f))
def get {s t : Ty} (v : Prog false s (a t)) (i : Prog false s w) := (v.fork i).comp (.atom .look)
def len {s t : Ty} (v : Prog false s (a t)) := v.comp (.atom .len)
theorem pair {s t u : Ty} {f : Prog false s t} {g : Prog false s u} {x : s.T} {y : t.T} {z : u.T}
    {A B P : ℕ} (hf : (run f x).OK y A P) (hg : (run g x).OK z B P) :
    (run (f.fork g) x).OK (y,z) (A+(B+1)) P := hf.pass (hg.pass (Bill.one_ok _ _))
theorem seq {s t u : Ty} {f : Prog false s t} {g : Prog false t u} {x : s.T} {y : t.T} {z : u.T}
    {A B P : ℕ} (hf : (run f x).OK y A P) (hg : (run g y).OK z B P) :
    (run (f.comp g) x).OK z (A+B+1) P := (hf.pass hg).pay (Nat.zero_le P)

def Binary (v : Tape ℕ) := ∀ i<v.len, v.look i 0<2

def word (v : Tape ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => word v n + 2^n*v.look n 0

theorem word_lt {v : Tape ℕ} (hv : Binary v) {n : ℕ} (hn : n≤v.len) : word v n<2^n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have h1 := ih (by omega)
    have h2 := hv n (by omega)
    rw [word,pow_succ]
    rcases Nat.lt_or_ge (v.look n 0) 1 with h|h
    · simp [show v.look n 0=0 by omega]; omega
    · simp [show v.look n 0=1 by omega]; omega

theorem word_bit {v : Tape ℕ} (hv : Binary v) {n : ℕ} (hn : n≤v.len) (j : Fin n) :
    bit (word v n) j = (v.look j 0:AdaptiveLabelFrames.Bit) := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    rw [word,Nat.add_comm]
    unfold bit
    rw [Nat.testBit_two_pow_mul_add _ (word_lt hv (by omega : n≤v.len))]
    by_cases hj : (j:ℕ)<n
    · simpa only [if_pos hj,bit] using ih (by omega) ⟨j,hj⟩
    · have h : (j:ℕ)=n := by have := j.isLt; omega
      rw [h]; simp only [lt_self_iff_false,ite_false,Nat.sub_self]
      have hb := hv n (by omega)
      rcases Nat.lt_or_ge (v.look n 0) 1 with h|h
      · simp [show v.look n 0=0 by omega]
      · simp [show v.look n 0=1 by omega]

def packInit : Prog false Pack State := .fork (.atom (.lit 1)) (.atom (.lit 0))
def packStep : Prog false PackStep State :=
  let z := snd (.atom .snd)
  let scale := fst z
  let sample := get (snd (.atom .fst)) (fst (.atom .snd))
  .fork (op .mul scale (.atom (.lit 2))) (op .add (snd z) (op .mul scale sample))
def encode : Prog false Pack State := .loop (.atom .fst) packInit packStep

theorem encode_ok (v : Tape ℕ) (hv : Binary v) (n : ℕ) (hn : n≤v.len) :
    (run encode (n,v)).OK (2^n,word v n) (64*(n+1)) (2^n+3) := by
  let P := 2^n+3
  let f (i : ℕ) (z : State.T) := run packStep ((n,v),i,z)
  have hbody (i : ℕ) (hi : i<n) : (f i (2^i,word v i)).OK (2^(i+1),word v (i+1)) 50 P := by
    have hp := Nat.pow_le_pow_right (by decide : 0<2) (Nat.succ_le_of_lt hi)
    have hw := word_lt hv (by omega : i+1≤v.len)
    rw [word,pow_succ] at hw
    rw [pow_succ] at hp ⊢
    refine ⟨rfl,?_,?_,?_⟩ <;> simp only [f,packStep,op,fst,snd,get,Code.run,Atom.run,NOp.run,Bill.pay,Bill.pass,Bill.one,Bill.word,Ty.blank,max_le_iff,and_true] <;> dsimp [P] <;> omega
  have hsteps := Bill.native_steps_ok (v:=fun i => (2^i,word v i)) (f:=f) (fun _ => 50) n P (by dsimp [P]; have := Nat.lt_two_pow_self (n:=n); omega) hbody
  have hstart : (run packInit (n,v)).OK (2^0,word v 0) 3 P := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [packInit,Code.run,Atom.run,Bill.pass,Bill.one,Bill.word,P]
  let body (m : ℕ) := (run packInit (n,v)).pass fun z => Bill.steps z f m
  have h := ((Bill.one_ok n P).pass (f:=body) (hstart.pass hsteps)).pay (t:=1) (Nat.zero_le P)
  exact h.mono (by simp; omega) le_rfl

abbrev Input := p w (p Bits Bits)
abbrev ScanStep := p Input (p w w)
def endpoint : Prog false Input Bits := fst (.atom .snd)
def covector : Prog false Input Bits := snd (.atom .snd)
def dimension : Prog false Input w := len endpoint
def probe : Prog false ScanStep w :=
  let i := fst (.atom .snd)
  let prev := snd (.atom .snd)
  let v := Code.comp (.atom .fst) endpoint
  .ifz (op .lt i (fst (.atom .fst)))
    (.ifz (get v i) prev (.ifz (op .lt i prev) prev i)) prev

def scan : Prog false Input w := .loop dimension dimension probe

def First (v : Tape ℕ) (h p : ℕ) := h≤p ∧ p<v.len ∧ v.look p 0=1 ∧ ∀ j, h≤j → j<p → v.look j 0=0

/-- Orthogonality of the canonical prefix and unit norm imply the physical scan
has an eligible position. Its first hit is the abstract pivot of the chart. -/
theorem first_exists {E : Type*} [AddCommGroup E] [Module AdaptiveLabelFrames.Bit E] (V : Tape ℕ)
    (h : ℕ) (hV : Binary V) (B : (Fin V.len → AdaptiveLabelFrames.Bit) ≃ₗ[AdaptiveLabelFrames.Bit] E)
    (v : E) (c : E →ₗ[AdaptiveLabelFrames.Bit] AdaptiveLabelFrames.Bit) (hn : c v=1)
    (hread : ∀ j : Fin V.len, (V.look j 0:AdaptiveLabelFrames.Bit)=B.symm v j)
    (ho : ∀ j : Fin V.len, j.val<h → c (B (AdaptiveLabelFrames.unit j))=0) : ∃ p, First V h p := by
  let S := Finset.univ.filter (fun j : Fin V.len => j.val<h)
  have hs : ∀ j∈S, c (B (AdaptiveLabelFrames.unit j))=0 := fun j hj => ho j (Finset.mem_filter.mp hj).2
  let p := LinearAdaptedPivot.firstPivot B v c S hn hs
  have H := LinearAdaptedPivot.firstPivot_spec B v c S hn hs
  change (p∉S ∧ B.symm v p=1) ∧ ∀ j∉S, B.symm v j=1 → p≤j at H
  have he : h≤p.val := by by_contra! he; exact H.1.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
  have hp : V.look p 0=1 := by
    have hh := (hread p).trans H.1.2
    have hv := hV _ p.isLt
    by_contra! h1
    rw [show V.look p 0=0 by omega,Nat.cast_zero] at hh
    exact zero_ne_one hh
  refine ⟨p.val,he,p.isLt,hp,?_⟩
  intro j hj hjp
  have hjn : j<V.len := hjp.trans p.isLt
  have hz := hV j hjn
  by_contra! hz'
  let q : Fin V.len := ⟨j,hjn⟩
  have hq : q∉S := fun hq => (Nat.not_lt.mpr hj) (Finset.mem_filter.mp hq).2
  have hr : B.symm v q=1 := by rw [←hread]; change (V.look j 0:AdaptiveLabelFrames.Bit)=1; simp [show V.look j 0=1 by omega]
  exact (Nat.not_le.mpr hjp) (H.2 q hq hr)

theorem scan_ok (h p : ℕ) (v c : Tape ℕ) (hp : First v h p) :
    (run scan (h,v,c)).OK p (70*(v.len+1)) (v.len+3) := by
  let n := v.len
  let P := n+3
  let atStep (k : ℕ) := if p < k then p else n
  let f (i x : ℕ) := run probe ((h,v,c),i,x)
  obtain ⟨hh,hp,h1,hmin⟩ := hp
  have hbody (i : ℕ) (hi : i<n) : (f i (atStep i)).OK (atStep (i+1)) 60 P := by
    by_cases hlow : i<h
    · have ha : ¬ p < i := by omega
      have hb : ¬ p < i+1 := by omega
      refine ⟨?_,?_,?_,?_⟩ <;> simp [f,probe,endpoint,get,op,fst,snd,atStep,hlow,Nat.not_le.mpr hlow,ha,hb,Ty.blank,Code.run,Atom.run,NOp.run,Bill.pay,Bill.pass,Bill.one,Bill.word,P]
    by_cases hlt : i<p
    · have h0 := hmin i (by omega) hlt
      have ha : ¬ p < i := by omega
      have hb : ¬ p < i+1 := by omega
      refine ⟨?_,?_,?_,?_⟩ <;> simp [f,probe,endpoint,get,op,fst,snd,atStep,hlow,Nat.le_of_not_gt hlow,h0,ha,hb,Ty.blank,Code.run,Atom.run,NOp.run,Bill.pay,Bill.pass,Bill.one,Bill.word,P]
    by_cases he : i=p
    · subst i
      change p<n at hp
      refine ⟨?_,?_,?_,?_⟩ <;> simp [f,probe,endpoint,get,op,fst,snd,atStep,hlow,Nat.le_of_not_gt hlow,h1,hp,Nat.not_le.mpr hp,Ty.blank,Code.run,Atom.run,NOp.run,Bill.pay,Bill.pass,Bill.one,Bill.word,P]
    have hpi : p < i := by omega
    have hpn : p < i+1 := by omega
    by_cases h0 : v.look i 0=0 <;> refine ⟨?_,?_,?_,?_⟩ <;> simp [f,probe,endpoint,get,op,fst,snd,atStep,hlow,Nat.le_of_not_gt hlow,h0,hpi,hpn,Nat.le_of_lt hpi,Ty.blank,show ¬ i < p by omega,Code.run,Atom.run,NOp.run,Bill.pay,Bill.pass,Bill.one,Bill.word,P]
  have hl : (run dimension (h,v,c)).OK n 5 P := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [dimension,len,endpoint,fst,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one,Bill.word,n,P]
  have hinit : (run dimension (h,v,c)).OK (atStep 0) 5 P := by simpa [atStep] using hl
  have hs := Bill.native_steps_ok (v:=atStep) (f:=f) (fun _ => 60) n P (by dsimp [P]; omega) hbody
  have hm := (hl.pass (f:=fun m => (run dimension (h,v,c)).pass fun x => Bill.steps x f m) (hinit.pass hs)).pay (t:=1) (Nat.zero_le P)
  have result : (run scan (h,v,c)).OK (atStep n) (70*(n+1)) P := hm.mono (by simp; omega) le_rfl
  rw [show atStep n=p from if_pos hp] at result
  exact result


abbrev Found := p Input w
abbrev Gather := p Found w

def position (h p j : ℕ) := h + (if j<p-h then j else j+1)
def samples (h p n : ℕ) (C : Tape ℕ) := Tape.tab (n-h-1) fun j => C.look (position h p j) 0

def layout (h p : ℕ) (V C : Tape ℕ) : Layout :=
  let g := samples h p V.len C
  ⟨h,p-h,V.len-p-1,word V V.len,word g g.len⟩

theorem size (h p : ℕ) (V C : Tape ℕ) (hp : First V h p) : (layout h p V C).d=V.len := by
  obtain ⟨_,_,_⟩ := hp; dsimp [layout,Layout.d]; omega
theorem position_lt {h p n j : ℕ} (hp : h≤p) (hn : p<n) (hj : j<n-h-1) : position h p j<n := by
  dsimp [position]; split <;> omega
theorem sample_binary {h p n : ℕ} {C : Tape ℕ} (hh : h≤p) (hp : p<n) (hc : n=C.len) (hC : Binary C) : Binary (samples h p n C) := by
  intro i hi
  change i<n-h-1 at hi
  simp only [samples,Tape.look_tab,if_pos hi]
  exact hC _ (hc ▸ position_lt hh hp hi)

theorem layout_valid {h p : ℕ} {V C : Tape ℕ} (hp : First V h p) (hn : V.len=C.len) (hV : Binary V) (hC : Binary C) :
    (layout h p V C).Valid := by
  have hh := hp.1
  have hp' := hp.2.1
  have h1 := hp.2.2.1
  have hsize := size h p V C hp
  let g := samples h p V.len C
  have hg := sample_binary hh hp' hn hC
  have hsmall : 2^g.len≤2^V.len := Nat.pow_le_pow_right (by decide) (by change V.len-h-1≤V.len; omega)
  refine ⟨by change word V V.len<2^(layout h p V C).d; rw [hsize]; exact word_lt hV le_rfl,
    (word_lt hg (Nat.le_refl g.len)).trans_le (by simpa only [Layout.N,hsize] using hsmall),?_⟩
  have he := word_bit hV (Nat.le_refl V.len) ⟨p,hp'⟩
  have hbit : (word V V.len).testBit p=true := by
    by_contra! ha
    simp [bit,ha,h1] at he
  change ((word V V.len)/2^h).testBit (p-h)=true
  rw [Nat.testBit_div_two_pow,show p-h+h=p by omega,hbit]

def H : Prog false Found w := fst (.atom .fst)
def N : Prog false Found w := .comp (.atom .fst) dimension
def R : Prog false Found w := op .sub (.atom .snd) H
def Vbits : Prog false Found Bits := .comp (.atom .fst) endpoint
def Cbits : Prog false Found Bits := .comp (.atom .fst) covector
def count : Prog false Found w := op .sub (op .sub N H) (.atom (.lit 1))
def idx : Prog false Gather w :=
  let j : Prog false Gather w := .atom .snd
  op .add (.comp (.atom .fst) H) (.ifz (op .lt j (.comp (.atom .fst) R)) (op .add j (.atom (.lit 1))) j)
def gather : Prog false Found Bits := .tab count (get (.comp (.atom .fst) Cbits) idx)
def encodeV (n : Prog false Found w) := (n.fork Vbits).comp encode
def compact : Prog false Found w := snd ((count.fork gather).comp encode)
def masks : Prog false Found (p w w) := (snd (encodeV N)).fork compact
def output : Prog false Found Words := (N.fork (fst (encodeV N))).fork
  (((fst (encodeV H)).fork (fst (encodeV R))).fork masks)

/-- Uniform descriptor compiler from both numeric tapes in canonical column order. -/
def compile : Prog false Input Words := (Code.fork (.atom .id) scan).comp output

theorem count_ok (h p : ℕ) (V C : Tape ℕ) (P : ℕ) (hP : V.len+3≤P) :
    (run count ((h,V,C),p)).OK (V.len-h-1) 20 P := by
  refine ⟨rfl,?_,?_,?_⟩ <;> simp [count,N,H,dimension,endpoint,len,op,fst,Code.run,Atom.run,NOp.run,
    Bill.pay,Bill.pass,Bill.one,Bill.word]
  omega

theorem gather_ok (h p : ℕ) (V C : Tape ℕ) (hp : First V h p) (P : ℕ) (hP : V.len+3≤P) :
    (run gather ((h,V,C),p)).OK (samples h p V.len C) (90*(V.len+1)) P := by
  let n := V.len-h-1
  obtain ⟨hh,hp',_⟩ := hp
  have hrow (j : ℕ) (hj : j<n) : (run (get (.comp (.atom .fst) Cbits) idx) (((h,V,C),p),j)).OK
      (C.look (position h p j) 0) 65 P := by
    have he := position_lt hh hp' hj
    dsimp [position] at he
    by_cases hlt : j<p-h <;> refine ⟨?_,?_,?_,?_⟩ <;> simp [get,idx,Cbits,covector,H,R,fst,snd,op,position,hlt,
      Code.run,Atom.run,NOp.run,Bill.pay,Bill.pass,Bill.one,Bill.word,Ty.blank] <;> simp [hlt] at he <;> omega
  have ht := Bill.tab_ok (fun _ => 65) n P 0 (by dsimp [n]; omega) hrow
  exact (((count_ok h p V C P hP).pass ht).pay (t:=1) (Nat.zero_le P)).mono (by simp; dsimp [n]; nlinarith [Nat.sub_le (V.len-h) 1,Nat.sub_le V.len h]) le_rfl

theorem compile_ok (h p : ℕ) (V C : Tape ℕ) (hp : First V h p) (hn : V.len=C.len)
    (hV : Binary V) (hC : Binary C) :
    (run compile (h,V,C)).OK (layout h p V C).words (700*(V.len+1)) (2^V.len+2*V.len+16) := by
  let P := 2^V.len+2*V.len+16
  let u : Found.T := ((h,V,C),p)
  have hh := hp.1
  have hp' := hp.2.1
  have hP : V.len+3≤P := by dsimp [P]; nlinarith [Nat.zero_le (2^V.len)]
  have hscan := (scan_ok h p V C hp).mono le_rfl hP
  have hinit := pair (f:=(.atom .id : Prog false Input Input)) (x:=(h,V,C)) (Bill.one_ok (h,V,C) P) hscan
  have hN : (run N u).OK V.len 9 P := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [N,dimension,endpoint,len,fst,u,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one,Bill.word]
    omega
  have hH : (run H u).OK h 3 P := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [H,fst,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one]
  have hR : (run R u).OK (p-h) 8 P := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [R,H,fst,op,u,Code.run,Atom.run,NOp.run,Bill.pay,Bill.pass,Bill.one,Bill.word]
    omega
  have hX : (run Vbits u).OK V 5 P := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [Vbits,endpoint,fst,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one]
  have enc {v : Tape ℕ} (hv : Binary v) {n : ℕ} (hn : n≤v.len) (hs : n≤V.len) :
      (run encode (n,v)).OK (2^n,word v n) (64*(V.len+1)) P := (encode_ok v hv n hn).mono (by omega)
        (by have := Nat.pow_le_pow_right (by decide : 0<2) hs; dsimp [P]; omega)
  have eN := seq (pair hN hX) (enc hV le_rfl le_rfl)
  have eH := seq (pair hH hX) (enc hV (by omega) (by omega))
  have eR := seq (pair hR hX) (enc hV (by omega) (by omega))
  let g := samples h p V.len C
  have hg := sample_binary hh hp' hn hC
  have hG := seq (pair (count_ok h p V C P hP) (gather_ok h p V C hp P hP))
    (enc hg (Nat.le_refl g.len) (by change V.len-h-1≤V.len; omega))
  have dim := pair hN (seq eN (g:=(.atom .fst)) (Bill.one_ok (2^V.len) P))
  have scales := pair (seq eH (g:=(.atom .fst)) (Bill.one_ok (2^h) P)) (seq eR (g:=(.atom .fst)) (Bill.one_ok (2^(p-h)) P))
  have vals := pair (seq eN (g:=(.atom .snd)) (Bill.one_ok (word V V.len) P)) (seq hG (g:=(.atom .snd)) (Bill.one_ok (word g g.len) P))
  have result := seq hinit (pair dim (pair scales vals))
  have eqs := size h p V C hp
  change (run compile (h,V,C)).OK (((layout h p V C).d,2^(layout h p V C).d),(2^h,2^(p-h)),word V V.len,word g g.len) _ _
  rw [eqs]
  exact result.mono (by omega) le_rfl

/-- Reading the generated words gives exactly the two coordinate masks required
by the physical representative and phase proofs. -/
theorem layout_encodes {h p : ℕ} {V C : Tape ℕ} (hp : First V h p) (hn : V.len=C.len)
    (hV : Binary V) (hC : Binary C) {E : Type*} [AddCommGroup E] [Module AdaptiveLabelFrames.Bit E] :
    let l := layout h p V C
    ∀ (B : (Fin l.d → AdaptiveLabelFrames.Bit) ≃ₗ[AdaptiveLabelFrames.Bit] E) (v : E) (c : E →ₗ[AdaptiveLabelFrames.Bit] AdaptiveLabelFrames.Bit),
      (∀ j : Fin l.d, (V.look j 0:AdaptiveLabelFrames.Bit) = B.symm v j) →
      (∀ j : Fin l.d, (C.look j 0:AdaptiveLabelFrames.Bit) = c (B (AdaptiveLabelFrames.unit j))) → Encodes l B v c := by
  intro l B v c hV' hC'
  have hsize : l.d=V.len := size _ _ _ _ hp
  let g := samples h p V.len C
  have hbits := sample_binary hp.1 hp.2.1 hn hC
  have hlen : l.r+l.tailBits=g.len := by
    have h1 := hp.1
    have h2 := hp.2.1
    dsimp [l,layout,g,samples]; omega
  constructor
  · intro j
    let jj : Fin V.len := ⟨j,hsize ▸ j.isLt⟩
    exact (word_bit hV le_rfl jj).trans (hV' j)
  · intro j
    let jj : Fin g.len := ⟨j,hlen ▸ j.isLt⟩
    have hword := word_bit hbits le_rfl jj
    have hpos : position h p j=(slot l j).val := rfl
    change bit (word g g.len) j=c (B (AdaptiveLabelFrames.unit (slot l j)))
    calc _ = (g.look j 0:AdaptiveLabelFrames.Bit) := hword
         _ = (C.look (slot l j) 0:AdaptiveLabelFrames.Bit) := by
           simp only [g,samples,Tape.look_tab,if_pos (show (j:ℕ)<V.len-h-1 from jj.isLt),hpos]
         _ = _ := hC' _

abbrev RouteInput := p (p LinearPhysicalRouteRAM.Geom Input) w
def routeArgs : Prog false RouteInput LinearPhysicalRouteRAM.Input :=
  Code.fork ((fst (.atom .fst)).fork ((snd (.atom .fst)).comp compile)) (.atom .snd)

/-- Complete signed routing from the endpoint and covector tapes in canonical
order, with automatic pivot selection and multi-column lifting. -/
def route : Prog false RouteInput (a AdaptiveSignedRoutingRAM.Cell) := routeArgs.comp LinearPhysicalRouteRAM.compile

theorem route_ok (h p lowBits highBits f : ℕ) (dst : Bool) (V C : Tape ℕ) (hp : First V h p) (hn : V.len=C.len)
    (hV : Binary V) (hC : Binary C) :
    let s : LinearPhysicalRouteRAM.Shape := ⟨layout h p V C,lowBits,highBits,dst⟩
    (run route ((s.words,(h,V,C)),f)).OK (s.table f)
      (s.digitWork+600*(s.V^f+1)+700*(V.len+1)+25)
      (s.digitPeak+s.V^f+2^V.len+2*V.len+25) := by
  intro s
  let P := s.digitPeak+s.V^f+2^V.len+2*V.len+25
  let u : RouteInput.T := ((s.words,(h,V,C)),f)
  have hc := (compile_ok h p V C hp hn hV hC).mono le_rfl (show _ ≤ P by dsimp [P]; omega)
  have hg : (run (fst (.atom .fst) : Prog false RouteInput LinearPhysicalRouteRAM.Geom) u).OK s.words 3 P := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one]
  have hi : (run (snd (.atom .fst) : Prog false RouteInput Input) u).OK (h,V,C) 3 P := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [snd,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one]
  have ha := pair (pair hg (seq hi hc)) (g:=(.atom .snd)) (Bill.one_ok f P)
  have ht := (LinearPhysicalRouteRAM.compile_ok s (layout_valid hp hn hV hC) f).mono le_rfl (show _ ≤ P by dsimp [P]; nlinarith [Nat.zero_le (2^V.len)])
  exact (seq ha ht).mono (by omega) le_rfl

end
end AdaptiveDFT.LinearChartDescriptorRAM


