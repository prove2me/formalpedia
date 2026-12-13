-- Prove2me | Definitions.hex_65.hex_50.Def_DSubmissionAdaptiveNativeLinearAuxiliaryGramRAM
-- name    : DSubmissionAdaptiveNativeLinearAuxiliaryGramRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T20:05:15.773872+00:00
-- url     : https://prove2.me/theorems/6550cc15-0ab7-5eee-a9ac-dd155575a72f
-- title:
--   D module Submission.AdaptiveNative.LinearAuxiliaryGramRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_64.hex_f7.Def_DSubmissionAdaptiveNativeLinearAuxiliaryMatrixRAM
import Definitions.hex_1e.hex_d0.Def_DSubmissionAdaptiveNativeExplicitChartRepresentative

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Convert arbitrary packed physical vectors and Gram covectors

The common plane has separate forward and inverse matrices. Every letter
block adds its parity to each coordinate in either direction. -/
namespace AdaptiveDFT.LinearAuxiliaryGramRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveLabelFrames AdaptiveProductChart
open AdaptiveLabelFrames.RAM (pack layout)
open LinearAuxiliaryMatrixRAM (seq pair tabulate)
noncomputable section

abbrev Short := Ty.a w
abbrev Input := p w Short
abbrev Row := p Input w
abbrev Scan := p Row (p w w)
def fst {s u v : Ty} (f : Prog false s (p u v)) := f.comp (.atom .fst)
def snd {s u v : Ty} (f : Prog false s (p u v)) := f.comp (.atom .snd)
def len {s t : Ty} (f : Prog false s (Ty.a t)) := f.comp (.atom .len)
def get {s u : Ty} (f : Prog false s (Ty.a u)) (i : Prog false s w) := (f.fork i).comp (.atom .look)
def op {s : Ty} (o : NOp) (f g : Prog false s w) := (f.fork g).comp (.atom (.int o))
def lit {s : Ty} (n : ℕ) : Prog false s w := .atom (.lit n)
def addBit {s : Ty} (f g : Prog false s w) := op .mod (op .add f g) (lit 2)

def samples : Prog false Row Short := snd (.atom .fst)
def width : Prog false Row w := fst (.atom .fst)
def blockStart : Prog false Row w :=
  op .sub (.atom .snd) (op .mod (op .sub (.atom .snd) (lit 2)) width)
def step : Prog false Scan w :=
  addBit (snd (.atom .snd)) (get ((.atom .fst : Prog false Scan Row).comp samples)
    (op .add ((.atom .fst : Prog false Scan Row).comp blockStart) (fst (.atom .snd))))
def loop : Prog false Row w := .loop width (get samples (.atom .snd)) step
def first : Prog false Row w := get samples (lit 0)
def second : Prog false Row w := get samples (lit 1)
def cell (inverse : Bool) : Prog false Row w :=
  .ifz (.atom .snd) (if inverse then second else addBit first second)
    (.ifz (op .sub (.atom .snd) (lit 1)) (if inverse then addBit first second else first) loop)
def convert (inverse : Bool) : Prog false Input Short := .tab (len (.atom .snd)) (cell inverse)

def prefixSum (X : Tape ℕ) (i start : ℕ) : ℕ → ℕ
  | 0 => X.look i 0
  | k+1 => (prefixSum X i start k+X.look (start+k) 0)%2

theorem prefix_lt (X : Tape ℕ) (hb : ∀ j, X.look j 0<2) (i t k : ℕ) : prefixSum X i t k<2 := by
  cases k with
  | zero => exact hb _
  | succ k => exact Nat.mod_lt _ (by decide)

/-- Value of a non-plane row. This is also valid for guarded out-of-bounds reads. -/
theorem loop_ok (a i cap : ℕ) (X : Tape ℕ) (hb : ∀ j, X.look j 0<2)
    (hc : i+a+5≤cap) :
    (run loop ((a,X),i)).OK (prefixSum X i (i-(i-2)%a) a) (85*(a+1)) cap := by
  let x : Row.T := ((a,X),i)
  let t := i-(i-2)%a
  let f (k z : ℕ) := run step (x,k,z)
  have hstep (k : ℕ) (hk : k<a) : (f k (prefixSum X i t k)).OK (prefixSum X i t (k+1)) 75 cap := by
    have hc0 := hb (t+k)
    have hc1 := prefix_lt X hb i t k
    have hrem := Nat.mod_le (i-2) a
    have ht : t ≤ i := Nat.sub_le _ _
    have hh := Nat.mod_lt (prefixSum X i t k+X.look (t+k) 0) (by decide : 0<2)
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [f,step,samples,width,blockStart,addBit,fst,snd,get,op,lit,x,Code.run,Atom.run,NOp.run,
      Bill.one,Bill.word,Bill.pass,Bill.pay,Ty.blank]
    dsimp [t] at *
    omega
  have hs := Bill.native_steps_ok (v:=prefixSum X i t) (f:=f) (fun _ => 75) a cap (by omega) hstep
  have hw : (run width x).OK a 3 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [width,fst,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hz : (run (get samples (.atom .snd)) x).OK (prefixSum X i t 0) 8 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [get,samples,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  exact ((hw.pass (hz.pass hs)).pay (t:=1) (Nat.zero_le cap)).mono (by simp; omega) le_rfl

def convertedBit (inv : Bool) (a : ℕ) (X : Tape ℕ) (i : ℕ) :=
  let h := X.look 0 0
  let t := X.look 1 0
  if i=0 then (if inv then t else (h+t)%2) else
  if i=1 then (if inv then (h+t)%2 else h) else prefixSum X i (i-(i-2)%a) a

theorem branch {s t : Ty} {q : Prog false s w} {yes no : Prog false s t}
    {x : s.T} {n a b cap : ℕ} {v : t.T} (hq : (run q x).OK n a cap)
    (hab : (if n=0 then run yes x else run no x).OK v b cap) : (run (.ifz q yes no) x).OK v (a+b+1) cap :=
  (hq.pass (f:=fun k => if k=0 then run yes x else run no x) hab).pay (Nat.zero_le cap)

theorem cell_ok (inv : Bool) (a i cap : ℕ) (X : Tape ℕ) (hb : ∀ j, X.look j 0<2)
    (hc : i+a+5≤cap) :
    (run (cell inv) ((a,X),i)).OK (convertedBit inv a X i) (100*(a+1)) cap := by
  let x : Row.T := ((a,X),i)
  have h0 := hb 0
  have h1 := hb 1
  have h2 := Nat.mod_lt (X.look 0 0+X.look 1 0) (by decide : 0<2)
  by_cases hi0 : i=0
  · subst i
    cases inv <;> refine ⟨?_,?_,?_,?_⟩ <;> simp [cell,convertedBit,first,second,addBit,get,samples,snd,op,lit,
      Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay,Ty.blank] <;> omega
  by_cases hi1 : i=1
  · subst i
    cases inv <;> refine ⟨?_,?_,?_,?_⟩ <;> simp [cell,convertedBit,first,second,addBit,get,samples,snd,op,lit,
      Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay,Ty.blank] <;> omega
  have h : i-1≠0 := by omega
  have hlo : (run (op .sub (.atom .snd) (lit 1)) x).OK (i-1) 6 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [op,lit,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay,x]
    omega
  have htail := loop_ok a i cap X hb hc
  let mid := (if inv then addBit first second else first)
  have hbranch : (if i-1=0 then run mid x else run loop x).OK (prefixSum X i (i-(i-2)%a) a) (85*(a+1)) cap := by
    rw [if_neg h]; exact htail
  have hh := branch hlo hbranch
  have hall : (if i=0 then run (if inv then second else addBit first second) x
      else run (.ifz (op .sub (.atom .snd) (lit 1)) mid loop) x).OK (prefixSum X i (i-(i-2)%a) a) (6+85*(a+1)+1) cap := by
    rw [if_neg hi0]; exact hh
  simp only [convertedBit,if_neg hi0,if_neg hi1]
  exact (branch (s:=Row) (x:=x) (q:=.atom .snd) (Bill.one_ok i cap) hall).mono (by omega) le_rfl

theorem prefix_cast (X : Tape ℕ) (i start k : ℕ) :
    (prefixSum X i start k : Bit) = (X.look i 0:Bit)+∑ j ∈ range k, (X.look (start+j) 0:Bit) := by
  induction k with
  | zero => simp [prefixSum]
  | succ k ih => simp [prefixSum,ZMod.natCast_mod,ih,sum_range_succ,add_assoc]

theorem convert_ok {a L : ℕ} (inv : Bool) (x : Ambient L a) (cap : ℕ) (hc : L*a+2+a+6≤cap) :
    (run (convert inv) (a,pack (layout L a) x)).OK (pack (layout L a) (if inv then ungram x else gram x))
      (110*(L*a+3)*(a+1)) cap := by
  let X := pack (layout L a) x
  let n := L*a+1+1
  have hb (j : ℕ) : X.look j 0<2 := by
    by_cases hj : j<n
    · rw [Tape.look_of_lt _ _ hj]; exact (x _).val_lt
    · simp [X,pack,Tape.look,show ¬j<L*a+1+1 from hj]
  have hnum (k : Fin n) : convertedBit inv a X k =
      ((if inv then ungram x else gram x) (layout L a k)).val := by
    have tiny (z : Bit) : z.val < 2 := z.val_lt
    have mod2 (y z : Bit) : (y.val+z.val)%2=(y+z).val := by rw [ZMod.val_add]
    let Z := if inv then ungram x else gram x
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun t => ?_) k) k
    · change convertedBit inv a X 0 = ((if inv then ungram x else gram x) none).val
      cases inv <;> simp [convertedBit,X,ExplicitChartRepresentative.atHead,ExplicitChartRepresentative.atSecond,mod2,gram,ungram]
    · change convertedBit inv a X 1 = ((if inv then ungram x else gram x) (some none)).val
      cases inv <;> simp [convertedBit,X,ExplicitChartRepresentative.atHead,ExplicitChartRepresentative.atSecond,mod2,gram,ungram]
    · obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective t
      let k := finProdFinEquiv (i,j)
      have hk : layout L a k.succ.succ=some (some (i,j)) := by
        simp only [k,layout,Equiv.trans_apply,finSuccEquiv_succ,Equiv.optionCongr_apply,Option.map_some,Equiv.symm_apply_apply]
      have hi := i.isLt
      have hj := j.isLt
      have addr : k.succ.succ.val=2+(i.val*a+j.val) := by change j.val+a*i.val+1+1=_; ring
      have start : (2+(i.val*a+j.val))-((2+(i.val*a+j.val))-2)%a=2+i.val*a := by
        rw [Nat.add_sub_cancel_left,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hj]; omega
      have he : (((prefixSum X (2+(i.val*a+j.val)) (2+i.val*a) a):ℕ):Bit) =
          blockImage (fun v => x (some (some (i,v)))) j := by
        rw [prefix_cast,←Fin.sum_univ_eq_sum_range]
        rw [show X.look (2+(i.val*a+j.val)) 0=_ from ExplicitChartRepresentative.atBlock x i j,ZMod.natCast_zmod_val]
        unfold blockImage
        congr 1
        apply sum_congr rfl
        intro b _
        rw [Nat.add_assoc,show X.look (2+(i.val*a+b.val)) 0=_ from ExplicitChartRepresentative.atBlock x i b,
          ZMod.natCast_zmod_val]
      have hn : prefixSum X (2+(i.val*a+j.val)) (2+i.val*a) a<2 := prefix_lt X hb _ _ _
      have hv := congrArg ZMod.val he
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt hn] at hv
      change convertedBit inv a X k.succ.succ.val = _
      rw [addr,hk]
      unfold convertedBit
      simp only [show ¬2+(i.val*a+j.val)=0 by omega,show ¬2+(i.val*a+j.val)=1 by omega,ite_false,start]
      cases inv <;> exact hv
  let Y := pack (layout L a) (if inv then ungram x else gram x)
  have hrow (i : ℕ) (hi : i<n) : (run (cell inv) ((a,X),i)).OK (Y.look i 0) (100*(a+1)) cap := by
    rw [Tape.look_of_lt _ _ hi]
    change (run (cell inv) ((a,X),i)).OK (((if inv then ungram x else gram x) (layout L a ⟨i,hi⟩)).val) _ _
    rw [←hnum ⟨i,hi⟩]
    exact cell_ok inv a i cap X hb (by dsimp [n] at hi; omega)
  have hl : (run (len (.atom .snd) : Prog false Input w) (a,X)).OK n 3 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [len,Code.run,Atom.run,Bill.one,Bill.word,Bill.pass,Bill.pay,X,pack]; omega
  have ht := tabulate (len (.atom .snd)) (cell inv) (a,X) n 3 (100*(a+1)) cap _ (by dsimp [n]; omega) hl hrow
  have e : Tape.tab n (fun i => Y.look i 0)=Y := by
    apply Tape.ext_look (by rfl) 0; intro i hi; change i<n at hi; rw [Tape.look_tab,if_pos hi]
  rw [e] at ht
  exact ht.mono (by dsimp [n]; ring_nf; omega) le_rfl

end
end AdaptiveDFT.LinearAuxiliaryGramRAM


