-- Prove2me | Definitions.hex_b4.hex_cd.Def_SscTourQuota
-- name    : SscTourQuota
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:43:52.165523+00:00
-- url     : https://prove2.me/theorems/b4cd8abe-5d58-54dc-b04e-6425d212b75b
-- title:
--   Computing and validating the quotas
-- statement:
--   Validate the capacity and group sums at each layer and enumerate all feasible quota vectors.

import Definitions.hex_bd.hex_03.Def_SscTourPart
import Definitions.hex_3d.hex_7e.Def_SscTourFields
import Definitions.hex_2c.hex_99.Def_SscTourLocal

namespace Ssc.TourQuota

open D1 WordCode WordFunction SetMask TapeTask CoverQueryTask CoverTests GridWireWord Segments GridPorts
open TourHierarchy TourFields TourLocal

def entries (h z : ℕ) := (h+1)*z*z
def guessWidth (n h z : ℕ) := TourTuple.width n (entries h z)
def expected (n h i : ℕ) := min n (2^(h-i))
def rowSum (k : List Bool) (i p : ℕ) := rowSize (z k) (quota k i) p
def colSum (k : List Bool) (i q : ℕ) := offset (fun p=>quota k i p q) (z k)
def totalSum (k : List Bool) (i : ℕ) := total (z k) (quota k i)
def fits (k : List Bool) (i : ℕ) :=
  let z := z k
  let b := n k/z+1
  every z (fun p=>every z (fun q=>decide (quota k i p q≤TourFields.sizeOf k i p q))) &&
    decide (totalSum k i=expected (n k) (height k) i) &&
    every z (fun p=>decide (rowSum k i p≤b) && decide (colSum k i p≤b))
def valid (k : List Bool) := every (height k+1) (fits k)

variable {b : ℕ} {k : Store b→List Bool} {i p q n h z : Store b→ℕ}
def widthCode (N : Number n) (H : Number h) (Z : Number z) : Number (fun s=>guessWidth (n s) (h s) (z s)) :=
  times (times (times (plus H (constant 1)) Z) Z) (CoverGuess.precisionCode N)
def expectedCode (N : Number n) (H : Number h) (I : Number i) : Number (fun s=>expected (n s) (h s) (i s)) :=
  cappedPower (constant 2) (ChildMembership.minus H I) N
noncomputable def rowCode (K : Routine k) (I : Number i) (P : Number p) : Number (fun s=>rowSum (k s) (i s) (p s)) :=
  sumCode (f:=fun s j=>quota (k s) (i s) (p s) j) (zCode K) (quotaCode (lift K) (lift I) (lift P) (headIndex b))
noncomputable def colCode (K : Routine k) (I : Number i) (Q : Number q) : Number (fun s=>colSum (k s) (i s) (q s)) :=
  sumCode (f:=fun s j=>quota (k s) (i s) j (q s)) (zCode K) (quotaCode (lift K) (lift I) (headIndex b) (lift Q))
noncomputable def totalCode (K : Routine k) (I : Number i) : Number (fun s=>totalSum (k s) (i s)) :=
  sumCode (f:=fun s j=>rowSum (k s) (i s) j) (zCode K) (rowCode (lift K) (lift I) (headIndex b))
noncomputable def fitsCode (K : Routine k) (I : Number i) : Truth (fun s=>fits (k s) (i s)) := by
  let Z := zCode K
  let j := headIndex b
  let q := headIndex (b+1)
  let k := lift (lift K)
  let l := lift (lift I)
  let cap := allCode Z (allCode (lift Z) (leTest (quotaCode k l (lift j) q) (sizeCode k l (lift j) q)))
  let total := eqTest (totalCode K I) (expectedCode (nCode K) (hCode K) I)
  let bnd := lift (plus (quotient (nCode K) Z) (constant 1))
  let sizes := allCode Z (conj (leTest (rowCode (lift K) (lift I) j) bnd) (leTest (colCode (lift K) (lift I) j) bnd))
  apply (conj (conj cap total) sizes).convert
  intro s;simp only [fits,Fin.cons_zero,Fin.tail_cons,lengthNat]
noncomputable def validCode (K : Routine k) : Truth (fun s=>valid (k s)) := by
  apply (allCode (plus (hCode K) (constant 1)) (fitsCode (lift K) (headIndex b))).convert
  intro s;simp only [valid,Fin.cons_zero,Fin.tail_cons,lengthNat]

theorem expectedEq (h i : ℕ) : expected (vertices h) h i=TourHierarchy.slots h i := by
  apply Nat.min_eq_right
  exact (Nat.pow_le_pow_right (by decide : 0<2) (show h-i≤h+1 by omega)).trans (Nat.le_succ _)

theorem validIff {h : ℕ} (E : Arcs (vertices h)) (z : ℕ) (w : List Bool) :
    let k := key (vertices h) h z (TourReach.word E) w
    valid k=true ↔ TourPart.Valid (vertices h) h z (TourFields.sizeOf k) (quota k) := by
  intro k
  have exactN : n k=vertices h := nKey ..
  have exactZ : TourFields.z k=z := zKey ..
  have exactH : height k=h := hKey ..
  simp only [valid,all,exactH,fits,Bool.and_eq_true,decide_eq_true_eq,exactN,exactZ,expectedEq,totalSum,rowSum,colSum]
  constructor
  · intro ok i hi
    obtain ⟨⟨caps,sum⟩,sizes⟩ := ok ⟨i,by omega⟩
    exact ⟨fun p hp q hq=>caps ⟨p,hp⟩ ⟨q,hq⟩,sum,fun p hp=>(sizes ⟨p,hp⟩).1,fun q hq=>(sizes ⟨q,hq⟩).2⟩
  · intro ok i
    obtain ⟨cap,sum,row,col⟩ := ok i.val (by have := i.isLt;omega)
    exact ⟨⟨fun p q=>cap p.val p.isLt q.val q.isLt,sum⟩,fun p=>⟨row p.val p.isLt,col p.val p.isLt⟩⟩

theorem bounded {N h z : ℕ} {cap r : ℕ→Widths} (V : TourPart.Valid N h z cap r)
    {i p q : ℕ} (hi : i≤h) (hp : p<z) (hq : q<z) : r i p q≤2^(h-i) := by
  let sum := (V i hi).2.1
  have row : r i p q≤rowSize z (r i) p := Finset.single_le_sum (f:=r i p) (fun _ _=>Nat.zero_le _) (Finset.mem_range.mpr hq)
  exact row.trans ((Finset.single_le_sum (f:=rowSize z (r i)) (fun _ _=>Nat.zero_le _) (Finset.mem_range.mpr hp)).trans_eq sum)

theorem tuple {h z N : ℕ} (r : ℕ→Widths) (hz : 0<z) (small : ∀i≤h,∀p<z,∀q<z,r i p q≤N) :
    ∃t<2^guessWidth N h z,let w := AssignmentTask.cursor (guessWidth N h z) t
      ∀i≤h,∀p<z,∀q<z,CoverGuess.value N w (slot z i p q)=r i p q := by
  let f (j : ℕ) := min N (r (j/z/z) (j/z%z) (j%z))
  obtain ⟨t,ht,hits⟩ := TourTuple.covers (bound:=N) (count:=entries h z) f (fun _ _=>Nat.min_le_left ..)
  refine ⟨t,ht,?_⟩
  intro w i hi p hp q hq
  have pack {a b : ℕ} (hb : b<z) : (a*z+b)/z=a ∧ (a*z+b)%z=b := by
    rw [Nat.mul_comm a z,Nat.mul_add_div hz,Nat.div_eq_of_lt hb,Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hb]
    exact ⟨rfl,rfl⟩
  have advance {a b c : ℕ} (ha : a<b) (hc : c<z) : a*z+c<b*z :=
    (Nat.add_lt_add_left hc _).trans_le (by rw [←Nat.succ_mul];exact Nat.mul_le_mul_right _ ha)
  have inside : slot z i p q<entries h z := advance (advance (by omega : i<h+1) hp) hq
  have eq := hits _ inside
  change CoverGuess.value N w (slot z i p q)=_ at eq
  rw [eq]
  simp only [f,slot,(pack (a:=i*z+p) hq).1,(pack (a:=i*z+p) hq).2,(pack (a:=i) hp).1,(pack (a:=i) hp).2,Nat.min_eq_right (small i hi p hp q hq)]

end Ssc.TourQuota


