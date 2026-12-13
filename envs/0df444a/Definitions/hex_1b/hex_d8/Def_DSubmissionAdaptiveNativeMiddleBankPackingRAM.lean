-- Prove2me | Definitions.hex_1b.hex_d8.Def_DSubmissionAdaptiveNativeMiddleBankPackingRAM
-- name    : DSubmissionAdaptiveNativeMiddleBankPackingRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T17:43:47.089971+00:00
-- url     : https://prove2.me/theorems/1bd80247-8939-583f-8c40-4a98ee4263da
-- title:
--   D module Submission.AdaptiveNative.MiddleBankPackingRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_b7.hex_66.Def_DSubmissionAdaptiveNativeMiddleGradeInjectionRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # The physical MiddleWalsh outer slices

A block starts at `start`. Each label has `slots` contiguous rows of width
`V`. This batch starts at row `pos`, takes up to `B` rows from each label,
and pads its bank to `B` rows with zeros. Extraction emits one address/value
pair per occupied scalar, in label, row and column order.
-/

namespace AdaptiveDFT.MiddleBankPackingRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open MiddleGradeInjectionRAM (Bank Data Rectangular)
noncomputable section

abbrev Row := a (c .left)
abbrev Params := p (p (p w w) (p w w)) (p w w)
abbrev Ready (t : Ty) := p (p Params w) t
abbrev Write := p w (c .left)
def params (W B V slots start pos : ℕ) : Params.T := (((W,B),V,slots),start,pos)
def count (B slots pos : ℕ) := min B (slots-pos)
def address (V slots start pos l r x : ℕ) := start+(l*slots+pos+r)*V+x

def fst {s u v : Ty} (x : Prog false s (p u v)) := Code.comp x (.atom .fst)
def snd {s u v : Ty} (x : Prog false s (p u v)) := Code.comp x (.atom .snd)
def op {s : Ty} (n : NOp) (x y : Prog false s w) := Code.comp (.fork x y) (.atom (.int n))
def get {s t : Ty} (x : Prog false s (a t)) (i : Prog false s w) := Code.comp (.fork x i) (.atom .look)
def labels : Prog false Params w := fst (fst (.atom .fst))
def height : Prog false Params w := snd (fst (.atom .fst))
def width : Prog false Params w := fst (snd (.atom .fst))
def slots : Prog false Params w := snd (snd (.atom .fst))
def start : Prog false Params w := fst (.atom .snd)
def pos : Prog false Params w := snd (.atom .snd)
def live : Prog false Params w :=
  let remaining := op .sub slots pos
  .ifz (op .lt height remaining) remaining height
def setup {t : Ty} : Prog false (p Params t) (Ready t) :=
  .fork (.fork (.atom .fst) (.comp (.atom .fst) live)) (.atom .snd)
def physical {s : Ty} (cfg : Prog false s Params) (l r x : Prog false s w) : Prog false s w :=
  let row := op .add (op .add (op .mul l (cfg.comp slots)) (cfg.comp pos)) r
  op .add (op .add (cfg.comp start) (op .mul row (cfg.comp width))) x

theorem seq {s t u : Ty} {f : Prog false s t} {g : Prog false t u}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (run f x).OK y k cap)
    (hg : (run g y).OK z l cap) : (run (f.comp g) x).OK z (k+l+1) cap :=
  (hf.pass hg).pay (Nat.zero_le cap)
theorem array {s t : Ty} {f : Prog false s w} {g : Prog false (p s w) t}
    {x : s.T} {ys : ℕ → t.T} {n k cap : ℕ} {W : ℕ → ℕ} (hn : n ≤ cap)
    (hf : (run f x).OK n k cap) (hg : ∀ i<n, (run g (x,i)).OK (ys i) (W i) cap) :
    (run (f.tab g) x).OK (Tape.tab n ys) (k+3+4*n+∑ i ∈ range n,W i) cap := by
  have ht := Bill.tab_ok W n cap t.blank hn hg
  have hh := (hf.pass (f:=fun l => Bill.tab l t.blank (fun i => run g (x,i))) ht).pay (t:=1) (Nat.zero_le cap)
  exact hh.mono (by simp [sum_add_distrib]; omega) le_rfl

/-- Each occupied coordinate lies in this block, including the last partial batch. -/
theorem address_lt {W B V slots start pos l r x : ℕ} (hl : l<W) (hr : r<count B slots pos) (hx : x<V) :
    address V slots start pos l r x < start+W*slots*V := by
  have hrem := (lt_min_iff.mp hr).2
  have hlabel := Nat.mul_le_mul_right slots (Nat.succ_le_of_lt hl)
  rw [Nat.succ_mul] at hlabel
  have hrow : l*slots+pos+r < W*slots := by omega
  have hcol := Nat.mul_le_mul_right V (Nat.succ_le_of_lt hrow)
  rw [Nat.succ_mul] at hcol
  unfold address
  omega

/-- All intermediate word bounds, with the enclosing signal's length supplied
as N. Slots and dimensions are included even for empty slices. -/
def cap (W B V slots N : ℕ) := N+W+B+V+slots+2

theorem setup_ok (t : Ty) (W B V s start pos N : ℕ) (X : t.T) :
    (run setup (params W B V s start pos,X)).OK ((params W B V s start pos,count B s pos),X)
      75 (cap W B V s N) := by
  by_cases hk : B<s-pos <;> refine ⟨?_,?_,?_,?_⟩ <;>
    simp [setup,live,count,slots,height,MiddleBankPackingRAM.pos,params,op,fst,snd,Code.run,Atom.run,NOp.run,
      Bill.one,Bill.word,Bill.pass,Bill.pay,hk,cap] <;> try omega
  · exact hk.le
  · exact Nat.sub_le_iff_le_add.mp (Nat.le_of_not_gt hk)

abbrev In := p Params Row
abbrev Label := p (Ready Row) w
abbrev Grade := p Label w
abbrev Cell := p Grade w
def cfg : Prog false Cell Params := fst (fst (fst (fst (.atom .fst))))
def packCell : Prog false Cell (c .left) :=
  let input := fst (fst (.atom .fst))
  let which := snd (.atom .fst)
  let active := op .lt which (snd (fst input))
  .ifz active (.atom (.cz .left)) (get (snd input) (physical cfg (snd (fst (.atom .fst))) which (.atom .snd)))
def packRow : Prog false Grade Row := .tab (.comp (fst (fst (fst (.atom .fst)))) width) packCell
def packLabel : Prog false Label (a Row) := .tab (.comp (fst (fst (.atom .fst))) height) packRow
def packReady : Prog false (Ready Row) (Bank .left) := .tab (.comp (fst (.atom .fst)) labels) packLabel
def pack : Prog false In (Bank .left) := setup.comp packReady

def packed (W B V slots start pos : ℕ) (X : Tape ℂ) : Data :=
  Tape.tab W fun l => Tape.tab B fun r => Tape.tab V fun x =>
    if r<count B slots pos then X.look (address V slots start pos l r x) 0 else 0

theorem packed_rectangular (W B V slots start pos : ℕ) (X : Tape ℂ) :
    Rectangular W B V (packed W B V slots start pos X) := by
  refine ⟨rfl,fun l hl => ⟨?_,fun r hr => ?_⟩⟩ <;> simp_all [packed,Tape.look_tab]

theorem intermediate {W B V s a p l r x N : ℕ} (hl : l<W) (hr : r<count B s p) (hx : x<V)
    (hN : a+W*s*V≤N) :
    l*s≤N ∧ l*s+p≤N ∧ l*s+p+r≤N ∧ (l*s+p+r)*V≤N ∧
      a+(l*s+p+r)*V≤N ∧ a+(l*s+p+r)*V+x≤N := by
  have h := address_lt (start:=a) hl hr hx
  unfold address at h
  have hscale := Nat.mul_le_mul_left (l*s+p+r) (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le x) hx))
  rw [Nat.mul_one] at hscale
  omega

set_option maxHeartbeats 1000000 in
theorem pack_ok (W B V s a p N : ℕ) (X : Tape ℂ) (hblock : a+W*s*V≤N) :
    (run pack (params W B V s a p,X)).OK (packed W B V s a p X)
      (300*(W+1)*(B+1)*(V+1)) (cap W B V s N) := by
  let C := params W B V s a p
  let K := cap W B V s N
  let I : (Ready Row).T := ((C,count B s p),X)
  have hw : W≤K := by dsimp [K,cap]; omega
  have hb : B≤K := by dsimp [K,cap]; omega
  have hv : V≤K := by dsimp [K,cap]; omega
  let val (l r x : ℕ) : ℂ := if r<count B s p then X.look (address V s a p l r x) 0 else 0
  have hl (l : ℕ) (hl : l<W) : (run packLabel (I,l)).OK
      (Tape.tab B fun r => Tape.tab V (val l r)) (240*(B+1)*(V+1)) K := by
    have hr (r : ℕ) (_ : r<B) : (run packRow ((I,l),r)).OK (Tape.tab V (val l r)) (208*(V+1)) K := by
      have hc (x : ℕ) (hx : x<V) : (run packCell (((I,l),r),x)).OK (val l r x) 180 K := by
        by_cases ha : r<count B s p
        · obtain ⟨h1,h2,h3,h4,h5,h6⟩ := intermediate hl ha hx hblock
          refine ⟨?_,?_,?_,?_⟩ <;> simp [packCell,cfg,physical,slots,width,start,pos,fst,snd,get,op,Code.run,Atom.run,NOp.run,
            Bill.one,Bill.word,Bill.pass,Bill.pay,Ty.blank,I,C,params,K,cap,val,address,ha]
          omega
        · refine ⟨?_,?_,?_,?_⟩ <;> simp [packCell,fst,snd,op,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,
            Bill.pay,I,K,cap,val,ha]
      have hsize : (run (.comp (fst (fst (fst (.atom .fst)))) width : Prog false Grade w) ((I,l),r)).OK V 14 K := by
        refine ⟨rfl,?_,?_,?_⟩ <;> simp [width,fst,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
      exact (array hv hsize hc).mono (by simp; omega) le_rfl
    have hsize : (run (.comp (fst (fst (.atom .fst))) height : Prog false Label w) (I,l)).OK B 14 K := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [height,fst,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
    exact (array hb hsize hr).mono (by simp; ring_nf; omega) le_rfl
  have hsize : (run (.comp (fst (.atom .fst)) labels : Prog false (Ready Row) w) I).OK W 14 K := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [labels,fst,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have ready := array (W:=fun _ => 240*(B+1)*(V+1)) hw hsize hl
  apply (seq (setup_ok Row W B V s a p N X) ready).mono _ le_rfl
  simp
  ring_nf
  omega

abbrev Out := p Params (Bank .left)
abbrev Source := Ready (Bank .left)
abbrev OutputCell := p Source w
def outCfg : Prog false OutputCell Params := fst (fst (.atom .fst))
def outSpan : Prog false Source w :=
  op .mul (op .mul (.comp (fst (.atom .fst)) labels) (snd (.atom .fst))) (.comp (fst (.atom .fst)) width)

/-- Body for a shared global scatter. Its index enumerates occupied cells only. -/
def emit : Prog false OutputCell Write :=
  let i := .atom .snd
  let V := outCfg.comp width
  let H := snd (fst (.atom .fst))
  let q := op .div i V
  let l := op .div q H
  let r := op .mod q H
  let x := op .mod i V
  .fork (physical outCfg l r x) (get (get (get (snd (.atom .fst)) l) r) x)

def extract : Prog false Out (a Write) := setup.comp (.tab outSpan emit)

def value (U : Data) (l r x : ℕ) := ((U.look l (Tape.empty _)).look r (Tape.empty _)).look x 0
def write (B V s a p : ℕ) (U : Data) (i : ℕ) : ℕ × ℂ :=
  let h := count B s p
  let q := i/V
  let l := q/h
  let r := q%h
  let x := i%V
  (address V s a p l r x, value U l r x)
def entries (W B V s a p : ℕ) (U : Data) :=
  Tape.tab (W*count B s p*V) (write B V s a p U)

theorem volume {W B V s a p N : ℕ} (hN : a+W*s*V≤N) : W*count B s p*V≤N := by
  have h := Nat.mul_le_mul_right V (Nat.mul_le_mul_left W ((min_le_right B (s-p)).trans (Nat.sub_le s p)))
  exact h.trans (by omega)

set_option maxHeartbeats 2000000 in
theorem emit_ok (W B V s a p N i : ℕ) (U : Data) (hblock : a+W*s*V≤N) (hi : i<W*count B s p*V) :
    (run emit (((params W B V s a p,count B s p),U),i)).OK (write B V s a p U i) 250 (cap W B V s N) := by
  let h := count B s p
  have hv : 0<V := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hi)
  have hgood : 0<W*h := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hi)
  have hh : 0<h := Nat.pos_of_mul_pos_left hgood
  have hiq : i/V<W*h := (Nat.div_lt_iff_lt_mul hv).2 hi
  have hl : i/V/h<W := (Nat.div_lt_iff_lt_mul hh).2 hiq
  have hr : i/V%h<h := Nat.mod_lt _ hh
  have hx : i%V<V := Nat.mod_lt _ hv
  have hiN := hi.trans_le (volume hblock)
  have hq := Nat.div_le_self i V
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := intermediate hl hr hx hblock
  refine ⟨rfl,?_,?_,?_⟩ <;> simp [emit,outCfg,width,slots,start,pos,physical,fst,snd,get,op,Code.run,Atom.run,NOp.run,
    Bill.one,Bill.word,Bill.pass,Bill.pay,Ty.blank,params,cap]
  dsimp [h] at *
  omega

theorem extract_ok (W B V s a p N : ℕ) (U : Data) (hblock : a+W*s*V≤N) (hV : 0<V) :
    (run extract (params W B V s a p,U)).OK (entries W B V s a p U)
      (300*(W*count B s p*V+1)) (cap W B V s N) := by
  let C := params W B V s a p
  let h := count B s p
  let K := cap W B V s N
  let I : Source.T := ((C,h),U)
  have hn : W*h*V≤N := volume hblock
  have hm := Nat.mul_le_mul_left (W*h) (Nat.succ_le_of_lt hV)
  rw [Nat.mul_one] at hm
  have span : (run outSpan I).OK (W*h*V) 42 K := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [outSpan,labels,width,op,fst,snd,I,C,params,cap,K,Code.run,Atom.run,NOp.run,
      Bill.one,Bill.word,Bill.pass,Bill.pay]
    omega
  have ready := array (show W*h*V≤K by dsimp [K,cap]; omega) span (fun i hi => emit_ok W B V s a p N i U hblock hi)
  apply (seq (setup_ok (Bank .left) W B V s a p N U) ready).mono _ le_rfl
  simp [h]
  omega

theorem flatParts (w l x : ℕ) (hx : x<w) : (l*w+x)/w=l ∧ (l*w+x)%w=x := by
  have hw : 0<w := by omega
  rw [Nat.mul_comm l w,Nat.mul_add_div hw,Nat.div_eq_of_lt hx]
  simp [Nat.add_mod,Nat.mod_eq_of_lt hx]

theorem flatLt {w n l x : ℕ} (hl : l<n) (hx : x<w) : l*w+x<n*w := by
  have h := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hl)
  rw [Nat.succ_mul] at h
  omega

/-- Distinct occupied cells have distinct global write addresses. -/
theorem address_injective {B V s a p l r x m k y : ℕ}
    (hr : r<count B s p) (hk : k<count B s p) (hx : x<V) (hy : y<V)
    (he : address V s a p l r x=address V s a p m k y) : l=m ∧ r=k ∧ x=y := by
  have hrs : p+r<s := by have := (lt_min_iff.mp hr).2; omega
  have hks : p+k<s := by have := (lt_min_iff.mp hk).2; omega
  have h1 : (l*s+(p+r))*V+x = (m*s+(p+k))*V+y := by
    simpa only [address,Nat.add_assoc,Nat.add_left_cancel_iff] using he
  have h2 := congrArg (fun n => n/V) h1
  change ((l*s+(p+r))*V+x)/V=((m*s+(p+k))*V+y)/V at h2
  rw [(flatParts V _ _ hx).1,(flatParts V _ _ hy).1] at h2
  have h3 := congrArg (fun n => n/s) h2
  change (l*s+(p+r))/s=(m*s+(p+k))/s at h3
  rw [(flatParts s _ _ hrs).1,(flatParts s _ _ hks).1] at h3
  refine ⟨h3,?_,?_⟩
  · simpa [h3] using h2
  · simpa only [h2,Nat.add_left_cancel_iff] using h1

theorem pack_entry (W B V s a p : ℕ) (X : Tape ℂ) (hblock : a+W*s*V≤X.len)
    (l r x : ℕ) (hl : l<W) (hr : r<B) (hx : x<V) :
    value (run pack (params W B V s a p,X)).val l r x =
      if r<count B s p then X.look (address V s a p l r x) 0 else 0 := by
  rw [(pack_ok W B V s a p X.len X hblock).result]
  simp [value,packed,Tape.look_tab,hl,hr,hx]

theorem extract_entry (W B V s a p N : ℕ) (U : Data) (hblock : a+W*s*V≤N)
    (l r x : ℕ) (hl : l<W) (hr : r<count B s p) (hx : x<V) :
    (run extract (params W B V s a p,U)).val.look ((l*count B s p+r)*V+x) (0,0) =
      (address V s a p l r x,value U l r x) := by
  have h := flatLt (flatLt hl hr) hx
  rw [(extract_ok W B V s a p N U hblock (by omega)).result]
  simp [entries,Tape.look_tab,h,write,(flatParts V _ _ hx).1,(flatParts V _ _ hx).2,
    (flatParts (count B s p) _ _ hr).1,(flatParts (count B s p) _ _ hr).2]

/-- The total number of writes is exactly the occupied scalar count. -/
theorem extract_count (W B V s a p N : ℕ) (U : Data) (hblock : a+W*s*V≤N) (hV : 0<V) :
    (run extract (params W B V s a p,U)).val.len = W*count B s p*V := by
  rw [(extract_ok W B V s a p N U hblock hV).result]
  rfl

end
end AdaptiveDFT.MiddleBankPackingRAM


