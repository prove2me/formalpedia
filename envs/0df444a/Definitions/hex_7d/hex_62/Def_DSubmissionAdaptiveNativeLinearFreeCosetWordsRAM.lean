-- Prove2me | Definitions.hex_7d.hex_62.Def_DSubmissionAdaptiveNativeLinearFreeCosetWordsRAM
-- name    : DSubmissionAdaptiveNativeLinearFreeCosetWordsRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T19:41:50.830916+00:00
-- url     : https://prove2.me/theorems/7d621d66-1ad1-53d5-93e6-f0e9785194f2
-- title:
--   D module Submission.AdaptiveNative.LinearFreeCosetWordsRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_ae.hex_91.Def_DSubmissionAdaptiveNativeLinearFreeDescriptorsRAM
import Definitions.hex_64.hex_f7.Def_DSubmissionAdaptiveNativeLinearAuxiliaryMatrixRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Packed endpoint words on the differing coordinates of a free rectangle

Row zero of the translated kernel bank supplies its one-bit pivot representatives.
Every other row is already translated to colour one. Toggling a representative
when the requested colour is zero gives the original Python kernel order. -/

namespace AdaptiveDFT.LinearFreeCosetWordsRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveLinearCover (Bits Tuple FreeBit cosetLabel pivotChart representative)
open LinearCoverScoreRAM (difference tupleDifference)
open LinearCosetDifferenceOrder (translated coordinates)
open LinearAuxiliaryMatrixRAM (seq pair tabulate)
open LinearChartDescriptorRAM (word Binary)
noncomputable section

abbrev BitTape := Ty.a w
abbrev Rows := Ty.a BitTape
abbrev Letter := p w (p BitTape BitTape)
abbrev Params := p w w
abbrev Input := p Params (p Rows Rows)
abbrev At := p Input w
def fst {s u v : Ty} (f : Prog false s (p u v)) := f.comp (.atom .fst)
def snd {s u v : Ty} (f : Prog false s (p u v)) := f.comp (.atom .snd)
def len {s u : Ty} (f : Prog false s (Ty.a u)) := f.comp (.atom .len)
def get {s u : Ty} (f : Prog false s (Ty.a u)) (i : Prog false s w) := (f.fork i).comp (.atom .look)
def op {s : Ty} (o : NOp) (f g : Prog false s w) := (f.fork g).comp (.atom (.int o))
def lit {s : Ty} (n : ℕ) : Prog false s w := .atom (.lit n)

def corrected (flip : ℕ) (z r : Tape ℕ) := Tape.tab z.len (fun i => (z.look i 0+flip*r.look i 0)%2)
def colourDigit (s c i : ℕ) := c/2^(s-1-i)%2
def toggle (dst : Bool) (d : ℕ) := if dst then d else 1-d
def letters (dst : Bool) (c : ℕ) (Z R : Tape (Tape ℕ)) := Tape.tab Z.len (fun i =>
  let z := Z.look i (Tape.empty ℕ)
  word (corrected (toggle dst (colourDigit Z.len c i)) z (R.look i (Tape.empty ℕ))) z.len)
def join (q : ℕ) (v : Tape ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => q*join q v i + v.look i 0
def packed (dst : Bool) (q c : ℕ) (Z R : Tape (Tape ℕ)) := join q (letters dst c Z R) Z.len

def nbits : Prog false Letter w := len (fst (.atom .snd))
def bitCell : Prog false (p Letter w) w :=
  let bits := snd (.atom .fst)
  let i := (.atom .snd : Prog false (p Letter w) w)
  op .mod (op .add (get (fst bits) i) (op .mul (fst (.atom .fst)) (get (snd bits) i))) (lit 2)
def packLetter : Prog false Letter w :=
  snd ((nbits.fork (.tab nbits bitCell)).comp LinearChartDescriptorRAM.encode)

theorem packLetter_ok (flip : ℕ) (z r : Tape ℕ) (cap : ℕ) (hf : flip≤1)
    (hz : Binary z) (hr : Binary r) (hsize : r.len=z.len) (hc : 2^z.len+3≤cap) :
    (run packLetter (flip,z,r)).OK (word (corrected flip z r) z.len) (135*(z.len+1)) cap := by
  let x : Letter.T := (flip,z,r)
  have hcap := Nat.lt_two_pow_self (n:=z.len)
  have hn : (run nbits x).OK z.len 5 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [nbits,len,fst,x,Code.run,Atom.run,Bill.one,Bill.word,Bill.pay,Bill.pass]; omega
  have hrw (i : ℕ) (hi : i<z.len) : (run bitCell (x,i)).OK ((z.look i 0+flip*r.look i 0)%2) 55 cap := by
    have hb := hz i hi
    have hbr := hr i (hsize ▸ hi)
    have hf' := Nat.mul_le_mul hf hbr.le
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [bitCell,fst,snd,op,lit,get,x,Code.run,Atom.run,NOp.run,
      Bill.one,Bill.word,Bill.pay,Bill.pass,Ty.blank]; omega
  have ht := tabulate nbits bitCell x z.len 5 55 cap _ (by omega) hn hrw
  have hbin : Binary (corrected flip z r) := by
    intro i hi
    change i<z.len at hi
    rw [corrected,Tape.look_tab,if_pos hi]
    exact Nat.mod_lt _ (by decide)
  have he := (LinearChartDescriptorRAM.encode_ok (corrected flip z r) hbin z.len le_rfl).mono le_rfl hc
  have hh := seq (pair hn ht) he
  exact (seq hh (g:=.atom .snd) (Bill.one_ok _ cap)).mono (by omega) le_rfl

def zRows : Prog false At Rows := fst (snd (.atom .fst))
def expArgs : Prog false At (p w w) :=
  (lit 2).fork (op .sub (op .sub (len zRows) (lit 1)) (.atom .snd))
def pickBit : Prog false (p w w) w := op .mod (op .div (.atom .fst) (.atom .snd)) (lit 2)
def bit : Prog false At w :=
  ((snd (fst (.atom .fst))).fork (expArgs.comp LinearCoverInitialRAM.power)).comp pickBit
def colour (dst : Bool) : Prog false At w := if dst then bit else op .sub (lit 1) bit
def arg (dst : Bool) : Prog false At Letter :=
  (colour dst).fork ((get zRows (.atom .snd)).fork (get (snd (snd (.atom .fst))) (.atom .snd)))
def num : Prog false Input w := len (fst (.atom .snd))
def digitTape (dst : Bool) : Prog false Input BitTape := .tab num ((arg dst).comp packLetter)
abbrev Fold := p w BitTape
def advance : Prog false (p Fold (p w w)) w :=
  op .add (op .mul (fst (.atom .fst)) (snd (.atom .snd))) (get (snd (.atom .fst)) (fst (.atom .snd)))
def fold : Prog false Fold w := .loop (len (.atom .snd)) (lit 0) advance
def generate (dst : Bool) : Prog false Input w :=
  ((fst (.atom .fst)).fork (digitTape dst)).comp fold

theorem join_lt (q : ℕ) (v : Tape ℕ) (n : ℕ) (_hq : 0<q) (hn : n≤v.len) (hv : ∀ i<v.len,v.look i 0<q) :
    join q v n<q^n := by
  induction n with
  | zero => simp [join]
  | succ n ih =>
    have h := Nat.mul_le_mul_left q (Nat.succ_le_of_lt (ih (by omega)))
    rw [Nat.mul_succ] at h
    have hh := hv n (by omega)
    rw [join,pow_succ']
    omega

theorem fold_ok (q : ℕ) (v : Tape ℕ) (c : ℕ) (hq : 0<q) (hv : ∀ i<v.len,v.look i 0<q)
    (hlen : v.len≤c) (hN : q^v.len≤c) :
    (run fold (q,v)).OK (join q v v.len) (45*(v.len+1)) c := by
  have hn : (run (len (.atom .snd) : Prog false Fold w) (q,v)).OK v.len 3 c := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [len,Code.run,Atom.run,Bill.one,Bill.word,Bill.pay,Bill.pass,hlen]
  have hr (i : ℕ) (hi : i<v.len) : (run advance ((q,v),i,join q v i)).OK (join q v (i+1)) 30 c := by
    have h := (join_lt q v (i+1) hq (by omega) hv).le.trans ((Nat.pow_le_pow_right hq (by omega : i+1≤v.len)).trans hN)
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [advance,fst,snd,op,get,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pay,Bill.pass,Ty.blank,join] at h ⊢
    omega
  have hzero : (run (lit 0 : Prog false Fold w) (q,v)).OK (join q v 0) 1 c := Bill.word_ok (Nat.zero_le _)
  have ht := Bill.native_steps_ok (v:=join q v) (f:=fun i z => run advance ((q,v),i,z)) (fun _ => 30) v.len c hlen hr
  let iter (n : ℕ) := (run (lit 0 : Prog false Fold w) (q,v)).pass (fun z => Bill.steps z (fun i t => run advance ((q,v),i,t)) n)
  exact ((hn.pass (f:=iter) (hzero.pass ht)).pay (t:=1) (Nat.zero_le c)).mono (by simp; omega) le_rfl

def shape (Z : Tape (Tape ℕ)) (s b : ℕ) := Z.len=s ∧ ∀ i<s,
  let z := Z.look i (Tape.empty ℕ)
  z.len=b ∧ Binary z

def work (s b : ℕ) := 360*(s+1)*(b+s+2)
def cap (s b : ℕ) := (2^b)^s+2^b+2^s+s+b+10

theorem letters_bound (dst : Bool) (s b c : ℕ) (Z R : Tape (Tape ℕ)) (hZ : shape Z s b) (i : ℕ) (hi : i<s) :
    (letters dst c Z R).look i 0<2^b := by
  rw [letters,Tape.look_tab,if_pos (hZ.1 ▸ hi)]
  obtain ⟨hlen,_⟩ := hZ.2 i hi
  rw [←hlen]
  apply LinearChartDescriptorRAM.word_lt _ le_rfl
  intro j hj
  change j<(Z.look i (Tape.empty ℕ)).len at hj
  rw [corrected,Tape.look_tab,if_pos hj]
  exact Nat.mod_lt _ (by decide)

theorem generate_ok (dst : Bool) (s b c : ℕ) (Z R : Tape (Tape ℕ)) (hZ : shape Z s b) (hR : shape R s b)
    (hc : c<2^s) : (run (generate dst) ((2^b,c),Z,R)).OK (packed dst (2^b) c Z R) (work s b) (cap s b) := by
  let N := cap s b
  let q := 2^b
  let x : Input.T := ((q,c),Z,R)
  have hs : s+3≤N := by dsimp [N,cap]; generalize (2:ℕ)^s=C; generalize (2:ℕ)^b=Q; omega
  have htwo : 2^s≤N := by dsimp [N,cap]; generalize (2:ℕ)^s=C; generalize (2:ℕ)^b=Q; omega
  have hq : q+3≤N := by dsimp [N,q,cap]; generalize (2:ℕ)^s=C; generalize (2:ℕ)^b=Q; omega
  have hf (i : ℕ) (hi : i<s) : (run ((arg dst).comp packLetter) (x,i)).OK
      ((letters dst c Z R).look i 0) (135*(b+1)+20*(s+1)+150) N := by
    let z := Z.look i (Tape.empty ℕ)
    let r := R.look i (Tape.empty ℕ)
    let e := s-1-i
    let D := colourDigit s c i
    have hD : D<2 := Nat.mod_lt _ (by decide)
    have hdiv := Nat.div_le_self c (2^e)
    have he : e ≤ s := by dsimp [e]; omega
    have hargs : (run expArgs (x,i)).OK (2,e) 30 N := by
      refine ⟨?_,?_,?_,?_⟩ <;> simp [expArgs,zRows,lit,fst,snd,len,op,x,hZ.1,e,Code.run,Atom.run,NOp.run,
        Bill.one,Bill.word,Bill.pay,Bill.pass]; omega
    have hp := seq hargs (LinearCoverInitialRAM.power_ok 2 e N (by decide) (by omega) ((Nat.pow_le_pow_right (by decide) he).trans htwo))
    have hcode : (run (snd (fst (.atom .fst)) : Prog false At w) (x,i)).OK c 5 N := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [snd,fst,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
    have hbit : (run pickBit (c,2^e)).OK D 14 N := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [pickBit,lit,op,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pay,Bill.pass]; dsimp [D,colourDigit] at hD; change c/2^e%2<2 at hD; omega
    have hbase := seq (pair hcode hp) hbit
    have hcolour : (run (colour dst) (x,i)).OK (toggle dst D) (20*(s+1)+70) N := by
      cases dst with
      | true => exact hbase.mono (by omega) le_rfl
      | false =>
        have hl : (run (lit 1 : Prog false At w) (x,i)).OK 1 1 N := Bill.word_ok (by omega)
        have hb := seq (pair hl hbase) (g:=.atom (.int .sub)) (Bill.word_ok (show 1-D≤N by omega))
        exact hb.mono (by omega) le_rfl
    have hrow : (run ((get zRows (.atom .snd)).fork (get (snd (snd (.atom .fst))) (.atom .snd))) (x,i)).OK (z,r) 26 N := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [zRows,get,fst,snd,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
    have h := packLetter_ok (toggle dst D) z r N (by cases dst <;> simp [toggle]; omega)
      (hZ.2 i hi).2 (hR.2 i hi).2 ((hR.2 i hi).1.trans (hZ.2 i hi).1.symm) (by rw [(hZ.2 i hi).1]; exact hq)
    rw [letters,Tape.look_tab,if_pos (hZ.1 ▸ hi),hZ.1]
    exact (seq (f:=arg dst) (pair hcolour hrow) h).mono (by dsimp [z]; rw [(hZ.2 i hi).1]; omega) le_rfl
  have hn : (run num x).OK Z.len 5 N := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [num,len,fst,x,Code.run,Atom.run,Bill.one,Bill.word,Bill.pay,Bill.pass,hZ.1]; omega
  have ht' := tabulate num ((arg dst).comp packLetter) x Z.len 5 _ N (fun i => (letters dst c Z R).look i 0)
    (by rw [hZ.1]; omega) hn (fun i hi => hf i (hZ.1 ▸ hi))
  have htape : Tape.tab Z.len (fun i => (letters dst c Z R).look i 0)=letters dst c Z R := by
    apply Tape.ext_look (by rfl) 0
    intro i hi
    change i<Z.len at hi
    rw [Tape.look_tab,if_pos hi]
  rw [htape] at ht'
  have hradix : (run (fst (.atom .fst) : Prog false Input w) x).OK q 3 N := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
  have hlen : (letters dst c Z R).len=s := hZ.1
  have hh := fold_ok q (letters dst c Z R) N (by positivity) (fun i hi => letters_bound dst s b c Z R hZ i (hlen ▸ hi))
    (by rw [hlen]; omega) (by rw [hlen]; dsimp [N,cap,q]; generalize (2:ℕ)^s=C; generalize (2:ℕ)^b=Q; omega)
  exact (seq (pair hradix ht') hh).mono (by dsimp [work]; rw [hZ.1,hlen]; ring_nf; omega) le_rfl

theorem tuple_shape {s b : ℕ} (z : AdaptiveLinearCondition.Difference s b) : shape (tupleDifference z) s b := by
  refine ⟨rfl,?_⟩
  intro i hi
  rw [Tape.look_of_lt _ _ hi]
  refine ⟨rfl,?_⟩
  intro j hj
  rw [Tape.look_of_lt _ _ hj]
  exact (z ⟨i,hi⟩).val ⟨j,hj⟩ |>.val_lt

theorem flat_zero (n : ℕ) : FlatLabelConvolutionRAM.pack n 0=0 := by
  rw [LinearCosetDifferenceOrder.pack_loc,Binary.bits_loc]
  simp

theorem translated_zero {s k : ℕ} (a : Tuple s (k+1)) (p : Fin s → Fin (k+1)) (hp : ∀ i, a i (p i)=1)
    (i : Fin s) : (translated a p hp 0 i).val=representative p i := by
  have hz : coordinates p 0=0 := rfl
  change (pivotChart a p (coordinates p 0)+representative p) i=_
  rw [hz,map_zero,zero_add]

/-- Read a packed alphabet letter from either coset at the same flat
Walsh address as the generated spectrum. -/
theorem letters_coset {s k : ℕ} (a : Tuple s (k+1)) (p : Fin s → Fin (k+1)) (hp : ∀ i,a i (p i)=1)
    (c : Bits (Fin s)) (u : Bits (Fin (s*k))) (i : Fin s) (dst : Bool) :
    let Z := tupleDifference (translated a p hp u)
    let R := tupleDifference (translated a p hp 0)
    let colour := if dst then c+1 else c
    (letters dst (FlatLabelConvolutionRAM.pack s c) Z R).look i.val 0 =
      word (difference (cosetLabel a p colour (coordinates p u) i)) (k+1) := by
  intro Z R colour
  have hi : i.val<Z.len := i.isLt
  rw [letters,Tape.look_tab,if_pos hi,Tape.look_of_lt Z _ hi,Tape.look_of_lt R _ i.isLt]
  have hcol : colourDigit Z.len (FlatLabelConvolutionRAM.pack s c) i.val=(c i).val := by
    simpa [colourDigit,Fin.val_rev,Nat.sub_sub,add_comm,Z,tupleDifference] using LinearCosetDifferenceOrder.pack_read s c i
  rw [hcol]
  let z := (translated a p hp u i).val
  let r := (translated a p hp 0 i).val
  change word (corrected (toggle dst (c i).val) (difference z) (difference r)) (k+1)=_
  congr 1
  apply Tape.ext_look (by rfl) 0
  intro j hj
  let w' : Fin (k+1) := ⟨j,hj⟩
  have hj' : j<k+1 := hj
  rw [corrected,Tape.look_tab,if_pos (show j<(difference z).len from hj'),Tape.look_of_lt (difference z) _ hj',
    Tape.look_of_lt (difference r) _ hj',Tape.look_of_lt (difference _) _ hj']
  have hrep := congrFun (translated_zero a p hp i) w'
  change ((z w').val+toggle dst (c i).val*(r w').val)%2=(cosetLabel a p colour (coordinates p u) i w').val
  change r w'=representative p i w' at hrep
  rw [hrep]
  change (((pivotChart a p (coordinates p u) i w')+representative p i w').val+_)%2=_
  change _=((pivotChart a p (coordinates p u) i w')+colour i*representative p i w').val
  rcases (show ∀ x : AdaptiveLinearCover.Bit,x=0 ∨ x=1 by decide) (c i) with hc|hc <;>
    rcases (show ∀ x : AdaptiveLinearCover.Bit,x=0 ∨ x=1 by decide) (representative p i w') with hr|hr <;>
    rcases (show ∀ x : AdaptiveLinearCover.Bit,x=0 ∨ x=1 by decide) (pivotChart a p (coordinates p u) i w') with hv|hv <;>
    cases dst <;> simp [toggle,colour,hc,hr,hv] <;> decide

end
end AdaptiveDFT.LinearFreeCosetWordsRAM


