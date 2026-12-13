-- Prove2me | Definitions.hex_5d.hex_14.Def_DSubmissionAdaptiveNativeLinearCosetDifferenceRAM
-- name    : DSubmissionAdaptiveNativeLinearCosetDifferenceRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T18:59:52.822852+00:00
-- url     : https://prove2.me/theorems/5d14ed33-e1be-51b4-a26b-01c1f7329371
-- title:
--   D module Submission.AdaptiveNative.LinearCosetDifferenceRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_ee.hex_df.Def_DSubmissionAdaptiveNativeLinearCosetDifferenceOrder
import Definitions.hex_f7.hex_72.Def_DSubmissionAdaptiveNativeLinearChartDescriptorRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Integer RAM generation of translated pivot-kernel differences

The code scans each completed coefficient row for its least one, inserts
the packed free bits, and writes the complementary parity at the pivot.
The result is the nonzero difference representation consumed by the tap evaluator. -/

namespace AdaptiveDFT.LinearCosetDifferenceRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveLinearCover LinearCosetDifferenceOrder LinearCoverScoreRAM
noncomputable section

def fst {s u v : Ty} (f : Prog false s (p u v)) := Code.comp f (.atom .fst)
def snd {s u v : Ty} (f : Prog false s (p u v)) := Code.comp f (.atom .snd)
def len {s u : Ty} (f : Prog false s (a u)) := Code.comp f (.atom .len)
def get {s u : Ty} (f : Prog false s (a u)) (i : Prog false s w) := Code.comp (.fork f i) (.atom .look)
def op {s : Ty} (o : NOp) (f g : Prog false s w) := Code.comp (.fork f g) (.atom (.int o))
def lit {s : Ty} (n : ℕ) : Prog false s w := .atom (.lit n)
def dist {s : Ty} (f g : Prog false s w) := op .add (op .sub f g) (op .sub g f)

theorem seq {s t u : Ty} {f : Prog false s t} {g : Prog false t u}
    {x : s.T} {y : t.T} {z : u.T} {a b cap : ℕ} (hf : (run f x).OK y a cap)
    (hg : (run g y).OK z b cap) : (run (f.comp g) x).OK z (a+b+1) cap :=
  (hf.pass hg).pay (Nat.zero_le cap)

theorem pair {s t u : Ty} {f : Prog false s t} {g : Prog false s u}
    {x : s.T} {y : t.T} {z : u.T} {a b cap : ℕ} (hf : (run f x).OK y a cap)
    (hg : (run g x).OK z b cap) : (run (f.fork g) x).OK (y,z) (a+(b+1)) cap :=
  hf.pass (hg.pass (Bill.one_ok _ _))

theorem branch {s t : Ty} {f : Prog false s w} {g h : Prog false s t}
    {x : s.T} {n a b cap : ℕ} {z : t.T} (hf : (run f x).OK n a cap)
    (hg : (if n=0 then run g x else run h x).OK z b cap) :
    (run (.ifz f g h) x).OK z (a+b+1) cap :=
  (hf.pass (f:=fun m => if m=0 then run g x else run h x) hg).pay (Nat.zero_le cap)

theorem makeTape {s t : Ty} (d : Prog false s w) (f : Prog false (p s w) t)
    (x : s.T) (out : Tape t.T) (a b cap : ℕ) (hc : out.len ≤ cap)
    (hd : (run d x).OK out.len a cap)
    (hf : ∀ i<out.len, (run f (x,i)).OK (out.look i t.blank) b cap) :
    (run (.tab d f) x).OK out (a+(b+4)*out.len+4) cap := by
  have h := (hd.pass (f:=fun n => Bill.tab n t.blank fun i => run f (x,i))
    (Bill.tab_ok (fun _ => b) out.len cap t.blank hc hf)).pay (t:=1) (Nat.zero_le cap)
  have he : Tape.tab out.len (fun i => out.look i t.blank) = out := by
    apply Tape.ext_look (by rfl) t.blank
    intro i hi
    change i<out.len at hi
    rw [Tape.look_tab,if_pos hi]
  rw [he] at h
  exact h.mono (by simp; ring_nf; omega) le_rfl

def decodeBit : Prog false (p (a w) w) w :=
  op .sub (get (.atom .fst) (.atom .snd)) (lit 1)
def decode : Prog false (a w) (a w) := .tab (.atom .len) decodeBit
def pivot : Prog false (a w) w :=
  .comp (.fork (lit 0) (.fork decode (.atom .id))) LinearChartDescriptorRAM.scan

def Least {s b : ℕ} (a : Tuple s b) (p : Fin s → Fin b) :=
  (∀ i, a i (p i)=1) ∧ ∀ i j, j<p i → a i j=0

theorem least_exists {s b : ℕ} (a : Tuple s b) (h : ∀ i, ∃ j, a i j=1) : ∃ p, Least a p := by
  classical
  let S (i : Fin s) := univ.filter (fun j => a i j=1)
  have hn (i : Fin s) : (S i).Nonempty := by
    obtain ⟨j,hj⟩ := h i
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  refine ⟨fun i => (S i).min' (hn i), fun i => (mem_filter.mp ((S i).min'_mem _)).2,?_⟩
  intro i j hj
  rcases (show ∀ x : Bit, x=0 ∨ x=1 by decide) (a i j) with hz|ho
  · exact hz
  · exact False.elim ((not_lt_of_ge ((S i).min'_le j (mem_filter.mpr ⟨mem_univ _,ho⟩))) hj)

theorem pivot_ok {b : ℕ} (v : Letter b) (j : Fin b)
    (h1 : v j=1) (hmin : ∀ i<j, v i=0) (cap : ℕ) (hc : b+4 ≤ cap) :
    (run pivot (coefficients (fun i => some (v i)))).OK j.val (105*(b+1)) cap := by
  let X := coefficients (fun i => some (v i))
  have hdec : (run decode X).OK (difference v) (22*(b+1)) cap := by
    apply (makeTape (.atom .len) decodeBit X (difference v) 1 12 cap (by change b≤cap; omega)
      (Bill.word_ok (show b≤cap by omega)) ?_).mono (by change 1+(12+4)*b+4≤_; omega) le_rfl
    intro i hi
    change i<b at hi
    have hx : X.look i 0 = (v ⟨i,hi⟩).val+1 := Tape.look_of_lt _ _ hi
    have hv := (v ⟨i,hi⟩).val_lt
    rw [Tape.look_of_lt _ _ hi]
    refine ⟨?_,?_,?_,?_⟩ <;> simp [decodeBit,op,get,lit,Code.run,Atom.run,NOp.run,Bill.one,
      Bill.word,Bill.pass,Bill.pay,Ty.blank,hx,difference]
    omega
  have hf : LinearChartDescriptorRAM.First (difference v) 0 j.val := by
    refine ⟨Nat.zero_le _,j.isLt,?_,?_⟩
    · rw [Tape.look_of_lt _ _ j.isLt]; change (v j).val=1; rw [h1]; decide
    · intro i _ hij
      have hi := hij.trans j.isLt
      rw [Tape.look_of_lt _ _ hi]; change (v ⟨i,hi⟩).val=0
      simp [hmin ⟨i,hi⟩ hij]
  have ha := pair (s:=a w) (f:=lit 0) (x:=X) (Bill.word_ok (Nat.zero_le cap))
    (pair (s:=a w) hdec (g:=.atom .id) (Bill.one_ok X cap))
  exact (seq ha ((LinearChartDescriptorRAM.scan_ok 0 j (difference v) X hf).mono le_rfl
    (by change b+3≤cap; omega))).mono (by change _+(70*(b+1))+1≤_; omega) le_rfl

/-- The two pairs encode (block count, free bits per block) and (block position,
packed address). Each block carries its completed ternary coefficient tape. -/
abbrev Meta := p (p w w) (p w w)
abbrev Row := p Meta (a w)
abbrev Seated := p Row w
abbrev Point := p Seated w
def shapeArgs : Prog false Point Meta := fst (fst (.atom .fst))
def blockCount := fst (fst shapeArgs)
def width := snd (fst shapeArgs)
def block := fst (snd shapeArgs)
def address := snd (snd shapeArgs)
def seat : Prog false Point w := snd (.atom .fst)
def rank : Prog false Point w :=
  .ifz (op .lt (.atom .snd) seat) (op .sub (.atom .snd) (lit 1)) (.atom .snd)
def shift : Prog false Point w :=
  op .add (op .mul (op .sub (op .sub blockCount (lit 1)) block) width) rank
def takeBit : Prog false (p w w) w :=
  op .mod (op .div (.atom .fst) (snd (.atom .id))) (lit 2)
def packedBit : Prog false Point w :=
  .comp (.fork address (.comp (.fork (lit 2) shift) LinearCoverInitialRAM.power)) takeBit
def insertBit : Prog false Point w :=
  .ifz (dist (.atom .snd) seat) (lit 0) packedBit
def insert : Prog false Seated (a w) := .tab (len (snd (.atom .fst))) insertBit

def writtenBit : Prog false (p (p (p w w) (a w)) w) w :=
  .ifz (dist (.atom .snd) (fst (fst (.atom .fst))))
    (snd (fst (.atom .fst))) (get (snd (.atom .fst)) (.atom .snd))
def write : Prog false (p (p w w) (a w)) (a w) := .tab (len (.atom .snd)) writtenBit
abbrev Inserted := p Seated (a w)
def complement : Prog false (p (a w) (a w)) w :=
  .comp LinearCoverScoreRAM.factor (.ifz (.atom .id) (lit 1) (lit 0))
def output : Prog false Inserted (a w) :=
  .comp (.fork (.fork (snd (.atom .fst))
    (.comp (.fork (snd (fst (.atom .fst))) (.atom .snd)) complement)) (.atom .snd)) write
def letter : Prog false Row (a w) :=
  .comp (.fork (.atom .id) (.comp (.atom .snd) pivot))
    (.comp (.fork (.atom .id) insert) output)

theorem shift_ok (s k i z p j cap : ℕ) (Y : Tape ℕ)
    (hi : i<s) (hp : p≤k) (hj : j≤k) (_hne : j≠p) (hc : s*k+s+k+4≤cap) :
    (run shift (((((s,k),(i,z)),Y),p),j)).OK (exponent s k i p j) 120 cap := by
  have ha : (s-1-i)*k ≤ s*k := Nat.mul_le_mul_right _ (by omega)
  by_cases hjp : j<p <;>
    refine ⟨?_,?_,?_,?_⟩ <;>
    simp [shift,rank,blockCount,shapeArgs,fst,snd,width,block,seat,op,lit,exponent,Code.run,Atom.run,NOp.run,
      Bill.one,Bill.word,Bill.pass,Bill.pay,hjp] <;> omega

theorem insert_ok {s k : ℕ} (p : Fin s → Fin (k+1)) (u : Bits (Fin (s*k)))
    (i : Fin s) (Y : Tape ℕ) (hy : Y.len=k+1) (cap : ℕ)
    (hc : 2^(s*k)+s*k+s+k+6 ≤ cap) :
    (run insert ((((s,k),(i.val,FlatLabelConvolutionRAM.pack (s*k) u)),Y),(p i).val)).OK
      (difference (hole p u i)) (300*(k+2)*(s*k+1)) cap := by
  let z := FlatLabelConvolutionRAM.pack (s*k) u
  let x : Seated.T := ((((s,k),(i.val,z)),Y),(p i).val)
  have hz : z < 2^(s*k) := FlatLabelConvolutionRAM.pack_lt _ u
  have hl : (run (len (snd (.atom .fst)) : Prog false Seated w) x).OK (k+1) 7 cap := by
    refine ⟨?_,?_,?_,?_⟩ <;> simp [x,len,snd,Code.run,Atom.run,Bill.word,Bill.one,Bill.pass,Bill.pay,hy]
    omega
  apply (makeTape _ insertBit x (difference (hole p u i)) 7 (20*(s*k+1)+180) cap
    (by change k+1≤cap; omega) hl ?_).mono (by change _+_*(k+1)+4≤_; ring_nf; omega) le_rfl
  intro j hj
  change j < k+1 at hj
  let q : Fin (k+1) := ⟨j,hj⟩
  rw [Tape.look_of_lt _ _ hj]
  change (run insertBit (x,j)).OK ((hole p u i q).val) _ _
  rw [hole_read]
  have hp := (p i).isLt
  have hi := i.isLt
  have hd : (run (dist (.atom .snd) seat) (x,j)).OK (j-(p i).val+((p i).val-j)) 25 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [dist,seat,snd,op,x,Code.run,Atom.run,NOp.run,Bill.word,Bill.one,Bill.pass,Bill.pay]
    omega
  by_cases he : q=p i
  · have hev : j=(p i).val := congrArg Fin.val he
    rw [if_pos he]
    have hdz : j-(p i).val+((p i).val-j)=0 := by omega
    have hbranch : (if j-(p i).val+((p i).val-j)=0 then run (lit 0 : Prog false Point w) (x,j)
        else run packedBit (x,j)).OK 0 1 cap := by rw [if_pos hdz]; exact Bill.word_ok (Nat.zero_le cap)
    exact (branch hd hbranch).mono (by omega) le_rfl
  · have hev : j≠(p i).val := fun h => he (Fin.ext h)
    rw [if_neg he]
    let e := exponent s k i (p i) j
    have hlt : e < s*k := by rw [show e=((order p).symm ⟨i,⟨q,he⟩⟩).rev.val from (slot_exponent p i q he).symm]; exact Fin.isLt _
    have heP : 2^e ≤ cap := (Nat.pow_le_pow_right (by decide) hlt.le).trans (by omega)
    have hsh := shift_ok s k i z (p i) j cap Y hi (by omega) (by omega) hev (by omega)
    have hpow := seq (pair (s:=Point) (x:=(x,j)) (f:=lit 2) (Bill.word_ok (show 2≤cap by omega)) hsh)
      (LinearCoverInitialRAM.power_ok 2 e cap (by decide) (by omega) heP)
    have ha : (run address (x,j)).OK z 10 cap := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [address,shapeArgs,snd,fst,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
    have ht : (run takeBit (z,2^e)).OK (z/2^e%2) 12 cap := by
      have hdiv := Nat.div_le_self z (2^e)
      have hmod := Nat.mod_lt (z/2^e) (by decide : 0<2)
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [takeBit,op,lit,snd,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay]
      omega
    have hb := seq (pair ha hpow) ht
    have hd' : j-(p i).val+((p i).val-j) ≠ 0 := by omega
    have hb' : (if j-(p i).val+((p i).val-j)=0 then run (lit 0 : Prog false Point w) (x,j) else run packedBit (x,j)).OK
        (z/2^e%2) (20*(e+1)+148) cap := by
      rw [if_neg hd']; exact hb.mono (by omega) le_rfl
    exact (branch hd hb').mono (by omega) le_rfl

theorem output_ok {s k : ℕ} (a : Tuple s (k+1)) (p : Fin s → Fin (k+1))
    (hp : ∀ i, a i (p i)=1) (u : Bits (Fin (s*k))) (i : Fin s) (M : Meta.T) (cap : ℕ) (hc : k+8 ≤ cap) :
    (run output (((M,coefficients (fun j => some (a i j))),(p i).val),difference (hole p u i))).OK
      (difference (translated a p hp u i).val) (230*(k+2)) cap := by
  let v := hole p u i
  let Y := coefficients (fun j => some (a i j))
  let P := (p i).val
  let c := (dot (a i) v+1).val
  let x : Inserted.T := (((M,Y),P),difference v)
  have hfalse : ¬ AdaptiveLinearCondition.unresolved (fun j => some (a i j)) v := by
    simp [AdaptiveLinearCondition.unresolved]
  have hfactor := (LinearCoverScoreRAM.factor_matches (fun j => some (a i j)) v).mono le_rfl (by omega : k+1+4≤cap)
  have hfinish : (run (.ifz (.atom .id) (lit 1) (lit 0) : Prog false w w)
      (AdaptiveLinearCondition.factor (fun j => some (a i j)) v)).OK c 4 cap := by
    rcases (show ∀ x : Bit, x=0 ∨ x=1 by decide) (dot (a i) v) with h|h <;>
      refine ⟨?_,?_,?_,?_⟩ <;> simp [c,AdaptiveLinearCondition.factor,hfalse,AdaptiveLinearCondition.parity,h,
        lit,Code.run,Atom.run,Bill.word,Bill.one,Bill.pass,Bill.pay,CharTwo.add_self_eq_zero] <;> first | omega | decide
  have hargs : (run (.fork (snd (fst (.atom .fst))) (.atom .snd) : Prog false Inserted (Ty.p (Ty.a w) (Ty.a w))) x).OK
      (Y,difference v) 7 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hs : (run (snd (.atom .fst) : Prog false Inserted w) x).OK P 3 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hsetup := pair (pair hs (seq hargs (seq hfactor hfinish))) (g:=.atom .snd) (Bill.one_ok (difference v) cap)
  let y : (Ty.p (Ty.p w w) (Ty.a w)).T := ((P,c),difference v)
  let out := difference (translated a p hp u i).val
  have hw : (run write y).OK out (60*(k+2)) cap := by
    have hl : (run (len (.atom .snd) : Prog false (Ty.p (Ty.p w w) (Ty.a w)) w) y).OK out.len 3 cap := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [len,y,difference,Code.run,Atom.run,Bill.one,Bill.word,Bill.pass,Bill.pay]
      omega
    apply (makeTape _ writtenBit y out 3 50 cap (by change k+1≤cap; omega) hl ?_).mono (by change _+_*(k+1)+4≤_; omega) le_rfl
    intro j hj
    change j<k+1 at hj
    let q : Fin (k+1) := ⟨j,hj⟩
    rw [Tape.look_of_lt _ _ hj]; change (run writtenBit (y,j)).OK (((translated a p hp u i).val q).val) 50 cap
    rw [translated_read]
    have hh : (difference v).look j 0=(v q).val := Tape.look_of_lt _ _ hj
    have hp' : P<k+1 := (p i).isLt
    by_cases he : q=p i
    · have hjp : j=P := congrArg Fin.val he
      rw [if_pos he]; refine ⟨?_,?_,?_,?_⟩ <;> simp [writtenBit,dist,snd,fst,op,y,Code.run,Atom.run,
        NOp.run,Bill.pay,Bill.pass,Bill.one,Bill.word,hjp,c,v]
    · have hn : j≠P := fun h => he (Fin.ext h)
      have hd : ¬(j-P=0 ∧ P-j=0) := by omega
      rw [if_neg he]; refine ⟨?_,?_,?_,?_⟩ <;> simp [writtenBit,dist,snd,fst,get,op,y,Code.run,Atom.run,
        NOp.run,Bill.pay,Bill.pass,Bill.one,Bill.word,hd,Ty.blank,hh,v]
      omega
  exact (seq hsetup hw).mono (by omega) le_rfl

abbrev Input := p (p w Rows) w
abbrev Generator := p w Rows
def arguments : Prog false (p Input w) Row :=
  let forms := snd (fst (.atom .fst))
  let k := fst (fst (.atom .fst))
  .fork (.fork (.fork (len forms) k) (.fork (.atom .snd) (snd (.atom .fst))))
    (get forms (.atom .snd))

/-- From (free bits per block, coded forms, flat address), produce every letter of one difference. -/
def atAddress : Prog false Input Rows :=
  .tab (len (snd (.atom .fst))) (.comp arguments letter)
def length : Prog false Generator w :=
  .comp (.fork (lit 2) (op .mul (len (.atom .snd)) (.atom .fst))) LinearCoverInitialRAM.power

/-- Generate all short differences in the order used by the flat Walsh transform. -/
def enumerate : Prog false Generator DifferenceBank := .tab length atAddress

def LetterWork (s k : ℕ) := 700*(k+2)*(s*k+1)
def RowWork (s k : ℕ) := 800*(s+1)*(k+2)*(s*k+1)
def Work (s k : ℕ) := 850*(2^(s*k)+1)*(s+1)*(k+2)*(s*k+1)
def Cap (s k : ℕ) := 2^(s*k)+s*k+s+k+8

theorem letter_ok {s k : ℕ} (a : Tuple s (k+1)) (p : Fin s → Fin (k+1))
    (hp : Least a p) (u : Bits (Fin (s*k))) (i : Fin s) (cap : ℕ) (hc : Cap s k ≤ cap) :
    (run letter (((s,k),(i.val,FlatLabelConvolutionRAM.pack (s*k) u)),coefficients (fun j => some (a i j)))).OK
      (difference (translated a p hp.1 u i).val) (LetterWork s k) cap := by
  let M : Meta.T := ((s,k),(i.val,FlatLabelConvolutionRAM.pack (s*k) u))
  let Y := coefficients (fun j => some (a i j))
  let X : Row.T := (M,Y)
  unfold Cap at hc
  have hpos := Nat.two_pow_pos (s*k)
  have h1 := pivot_ok (a i) (p i) (hp.1 i) (hp.2 i) cap (by omega)
  have h2 := insert_ok p u i Y rfl cap (by omega)
  have h3 := output_ok a p hp.1 u i M cap (by omega)
  have hpiv := seq (s:=Row) (x:=X) (f:=.atom .snd) (Bill.one_ok Y cap) h1
  have hpre := pair (s:=Row) (x:=X) (f:=.atom .id) (Bill.one_ok X cap) hpiv
  have hins := pair (s:=Seated) (x:=(X,(p i).val)) (f:=.atom .id) (Bill.one_ok _ cap) h2
  exact (seq hpre (seq hins h3)).mono (by unfold LetterWork; ring_nf; omega) le_rfl

theorem atAddress_ok {s k : ℕ} (a : Tuple s (k+1)) (p : Fin s → Fin (k+1))
    (hp : Least a p) (u : Bits (Fin (s*k))) (cap : ℕ) (hc : Cap s k ≤ cap) :
    (run atAddress ((k,tupleCoefficients (fun i j => some (a i j))),FlatLabelConvolutionRAM.pack (s*k) u)).OK
      (tupleDifference (translated a p hp.1 u)) (RowWork s k) cap := by
  let X := tupleCoefficients (fun i j => some (a i j))
  let z := FlatLabelConvolutionRAM.pack (s*k) u
  let arg : Input.T := ((k,X),z)
  have hs : s ≤ cap := by have := Nat.two_pow_pos (s*k); unfold Cap at hc; omega
  have hd : (run (len (snd (.atom .fst)) : Prog false Input w) arg).OK s 5 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [len,snd,arg,X,tupleCoefficients,Code.run,Atom.run,Bill.one,Bill.word,Bill.pass,Bill.pay,hs]
  apply (makeTape _ _ arg _ 5 (LetterWork s k+65) cap hs hd ?_).mono
    (by change _+_*(s)+4≤_; unfold RowWork LetterWork; ring_nf; omega) le_rfl
  intro j hj
  change j<s at hj
  let i : Fin s := ⟨j,hj⟩
  rw [Tape.look_of_lt _ _ hj]
  have hargs : (run arguments (arg,j)).OK (((s,k),(j,z)),coefficients (fun t => some (a i t))) 60 cap := by
    refine ⟨?_,?_,?_,?_⟩ <;> simp [arguments,len,fst,snd,get,arg,Code.run,Atom.run,Bill.one,Bill.word,
      Bill.pass,Bill.pay,Ty.blank,X,tupleCoefficients,hs,i]
    exact (Tape.look_of_lt _ _ hj)
  exact (seq hargs (letter_ok a p hp u i cap hc)).mono (by omega) le_rfl

def ordered {s k : ℕ} (a : Tuple s (k+1)) (p : Fin s → Fin (k+1)) (hp : Least a p) :
    Tape Bank := ⟨2^(s*k),fun t => tupleDifference (translated a p hp.1 ((FlatLabelConvolutionRAM.packEquiv (s*k)).symm t))⟩

theorem enumerate_ok {s k : ℕ} (a : Tuple s (k+1)) (p : Fin s → Fin (k+1))
    (hp : Least a p) (cap : ℕ) (hc : Cap s k ≤ cap) :
    (run enumerate (k,tupleCoefficients (fun i j => some (a i j)))).OK
      (ordered a p hp) (Work s k) cap := by
  let X := tupleCoefficients (fun i j => some (a i j))
  let x : Generator.T := (k,X)
  unfold Cap at hc
  have hpos := Nat.two_pow_pos (s*k)
  have hl : (run length x).OK (2^(s*k)) (20*(s*k+1)+20) cap := by
    have hargs : (run (.fork (lit 2) (op .mul (len (.atom .snd)) (.atom .fst)) : Prog false Generator (Ty.p w w)) x).OK
        (2,s*k) 15 cap := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [lit,op,len,x,X,tupleCoefficients,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,
        Bill.pass,Bill.pay]
      omega
    exact (seq hargs (LinearCoverInitialRAM.power_ok 2 (s*k) cap (by decide) (by omega) (by omega))).mono (by omega) le_rfl
  apply (makeTape length atAddress x (ordered a p hp) _ (RowWork s k) cap (by change 2^(s*k)≤cap; omega) hl ?_).mono
    (by change _+_*(2^(s*k))+4≤_; unfold Work RowWork; ring_nf; omega) le_rfl
  intro j hj
  change j<2^(s*k) at hj
  let t : Fin (2^(s*k)) := ⟨j,hj⟩
  let u := (FlatLabelConvolutionRAM.packEquiv (s*k)).symm t
  have he : FlatLabelConvolutionRAM.pack (s*k) u=j :=
    congrArg Fin.val ((FlatLabelConvolutionRAM.packEquiv (s*k)).apply_symm_apply t)
  rw [Tape.look_of_lt _ _ hj]
  have ht := atAddress_ok a p hp u cap hc
  rw [he] at ht
  exact ht

theorem ordered_read {s k : ℕ} (a : Tuple s (k+1)) (p : Fin s → Fin (k+1)) (hp : Least a p)
    (u : Bits (Fin (s*k))) (d : Bank) :
    (ordered a p hp).look (FlatLabelConvolutionRAM.pack (s*k) u) d = tupleDifference (translated a p hp.1 u) := by
  rw [Tape.look_of_lt _ _ (FlatLabelConvolutionRAM.pack_lt _ u)]
  change tupleDifference (translated a p hp.1 ((FlatLabelConvolutionRAM.packEquiv (s*k)).symm
    ((FlatLabelConvolutionRAM.packEquiv (s*k)) u))) = _
  rw [Equiv.symm_apply_apply]

open AdaptiveLinearCondition (Difference forms filled)

/-- The least one chosen by the RAM scan exists in every block of a live round. -/
def livePivots {s k : ℕ} (U : Finset (Difference s (k+1))) (hU : U.Nonempty) : Fin s → Fin (k+1) :=
  (least_exists (forms U) (AdaptiveLinearCondition.pivot_of_pending U hU)).choose

theorem livePivots_least {s k : ℕ} (U : Finset (Difference s (k+1))) (hU : U.Nonempty) :
    Least (forms U) (livePivots U hU) :=
  (least_exists (forms U) (AdaptiveLinearCondition.pivot_of_pending U hU)).choose_spec

/-- Specialization to the coefficient tapes produced by the conditional-expectation planner. -/
theorem enumerate_live {s k : ℕ} (U : Finset (Difference s (k+1))) (hU : U.Nonempty) :
    (run enumerate (k,tupleCoefficients (filled U))).OK
      (ordered (forms U) (livePivots U hU) (livePivots_least U hU)) (Work s k) (Cap s k) := by
  rw [AdaptiveLinearCondition.filled_eq_some_forms]
  exact enumerate_ok _ _ _ _ le_rfl

end
end AdaptiveDFT.LinearCosetDifferenceRAM


