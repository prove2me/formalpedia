-- Prove2me | Definitions.hex_17.hex_49.Def_DSubmissionAdaptiveNativeLinearAuxiliaryPivotMasksRAM
-- name    : DSubmissionAdaptiveNativeLinearAuxiliaryPivotMasksRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T20:07:20.824522+00:00
-- url     : https://prove2.me/theorems/17498663-10ee-5ed9-b5bc-018837ad0d53
-- title:
--   D module Submission.AdaptiveNative.LinearAuxiliaryPivotMasksRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_64.hex_f7.Def_DSubmissionAdaptiveNativeLinearAuxiliaryMatrixRAM
import Definitions.hex_f3.hex_95.Def_DSubmissionAdaptiveNativeLinearAdaptedPivot

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Generate short row masks by clearing and deleting the adapted pivot

Each entry uses a canonical coordinate of a native frame column, its pivot
coordinate, and a single bit of the endpoint. This is the tail of the
explicit adapted reader in its original increasing nonpivot order. -/

namespace AdaptiveDFT.LinearAuxiliaryPivotMasksRAM
open OAI.PowerSaving hiding Vec
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveLabelFrames (Bit)
open LinearAuxiliaryMatrixRAM (Vec Mat masks seq pair tabulate)
noncomputable section

abbrev Bits := a w
abbrev Bank := a Bits
abbrev Input := p (p w Bits) Bank
abbrev Row := p Input w
abbrev At := p Row w
def fst {s u v : Ty} (f : Prog false s (p u v)) := f.comp (.atom .fst)
def snd {s u v : Ty} (f : Prog false s (p u v)) := f.comp (.atom .snd)
def len {s t : Ty} (f : Prog false s (a t)) := f.comp (.atom .len)
def get {s u : Ty} (f : Prog false s (a u)) (i : Prog false s w) := (f.fork i).comp (.atom .look)
def op {s : Ty} (o : NOp) (f g : Prog false s w) := (f.fork g).comp (.atom (.int o))
def lit {s : Ty} (n : ℕ) : Prog false s w := .atom (.lit n)
def pivot : Prog false Row w := fst (fst (.atom .fst))
def position : Prog false Row w :=
  .ifz (op .lt (.atom .snd) pivot) (op .add (.atom .snd) (lit 1)) (.atom .snd)
def coord : Prog false At w := (Code.atom .fst).comp position
def pinned : Prog false At w := (Code.atom .fst).comp pivot
def col : Prog false At Bits := get (snd (fst (.atom .fst))) (.atom .snd)
def endpoint : Prog false At Bits := snd (fst (fst (.atom .fst)))
def entry : Prog false At w :=
  op .mod (op .add (get col coord) (op .mul (get col pinned) (get endpoint coord))) (lit 2)
def count : Prog false Row w := len (snd (.atom .fst))
def row : Prog false Row w :=
  snd ((count.fork (.tab count entry)).comp LinearChartDescriptorRAM.encode)
def generate : Prog false Input Bits := .tab (len (.atom .snd)) row

def matrix {n : ℕ} (p : Fin (n+1)) (v : Vec (n+1)) (U : Fin n → Vec (n+1)) : Mat n :=
  fun i j => U j (p.succAbove i) + U j p*v (p.succAbove i)

theorem read_adapted {n : ℕ} {E : Type*} [AddCommGroup E] [Module Bit E]
    (B : Vec (n+1) ≃ₗ[Bit] E) (v : E) (c : E →ₗ[Bit] Bit) (p : Fin (n+1))
    (hp : B.symm v p=1) (X : Fin n → E) (i j : Fin n) :
    matrix p (B.symm v) (fun j => B.symm (X j)) i j =
      (LinearAdaptedPivot.read B v c p hp (X j)).2.val (p.succAbove i) := rfl

def bits {n : ℕ} (v : Vec n) : Tape ℕ := ⟨n,fun i => (v i).val⟩
theorem word_bits {n : ℕ} (v : Vec n) : LinearChartDescriptorRAM.word (bits v) n = LinearAuxiliaryMatrixRAM.pack v := by
  have h (k : ℕ) : LinearChartDescriptorRAM.word (bits v) k = ∑ j : Fin k, (bits v).look j 0*2^j.val := by
    induction k with
    | zero => simp [LinearChartDescriptorRAM.word]
    | succ k ih => rw [LinearChartDescriptorRAM.word,ih,Fin.sum_univ_castSucc]; simp [mul_comm]
  rw [h,LinearAuxiliaryMatrixRAM.pack,Binary.bits_loc]
  apply sum_congr rfl; intro i _; rw [Tape.look_of_lt _ _ i.isLt]; rfl

theorem generate_ok {n : ℕ} (p : Fin (n+1)) (v : Vec (n+1)) (U : Fin n → Vec (n+1))
    (V : Tape ℕ) (D : Tape (Tape ℕ)) (cap : ℕ) (hc : 2^n+n+6≤cap) (hlen : D.len=n)
    (hv : ∀ i : Fin (n+1), V.look i 0=(v i).val)
    (hd : ∀ i : Fin n, ∀ k : Fin (n+1), (D.look i (Tape.empty _)).look k 0 = (U i k).val) :
    (run generate ((p.val,V),D)).OK (masks (matrix p v U)) (235*(n+1)^2) cap := by
  let x : Input.T := ((p.val,V),D)
  have hpos := Nat.two_pow_pos n
  have hl : (run (len (.atom .snd) : Prog false Input w) x).OK n 3 cap := by
    refine ⟨?_,?_,?_,?_⟩ <;> simp [len,x,Code.run,Atom.run,Bill.one,Bill.word,Bill.pass,Bill.pay,hlen]
    omega
  let M := matrix p v U
  have hrow (r : ℕ) (hr : r<n) : (run row (x,r)).OK ((masks M).look r 0) (220*(n+1)) cap := by
    let i : Fin n := ⟨r,hr⟩
    let q := p.succAbove i
    let y : Row.T := (x,r)
    have hp := p.isLt
    have hq : q.val = if r<p.val then r else r+1 := by
      by_cases h : i.castSucc<p
      · rw [show q=i.castSucc from Fin.succAbove_of_castSucc_lt _ _ h,if_pos (show r<p.val from h)]; rfl
      · rw [show q=i.succ from Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h),if_neg (show ¬r<p.val from h)]; rfl
    have hdim : (run count y).OK n 5 cap := by
      refine ⟨?_,?_,?_,?_⟩ <;> simp [count,len,snd,x,y,Code.run,Atom.run,Bill.one,Bill.word,Bill.pass,Bill.pay,hlen]
      omega
    have he (j : ℕ) (hj : j<n) : (run entry (y,j)).OK ((bits (M i)).look j 0) 145 cap := by
      let l : Fin n := ⟨j,hj⟩
      have hbits {b : Bit} : b.val≤1 := Nat.le_of_lt_succ b.val_lt
      have hm : (U l p).val*(v q).val≤1 := by simpa using Nat.mul_le_mul (hbits (b:=U l p)) (hbits (b:=v q))
      have hu := hbits (b:=U l q)
      have hk := q.isLt
      have hup : (D.look j (Tape.empty ℕ)).look p.val 0=(U l p).val := hd l p
      have hcast : ((U l q).val+(U l p).val*(v q).val)%2 = (U l q+U l p*v q).val := by
        rw [ZMod.val_add,ZMod.val_mul,Nat.add_mod_mod]
      rw [Tape.look_of_lt _ _ hj]
      change (run entry (y,j)).OK (U l q+U l p*v q).val _ _
      rw [←hcast]
      by_cases h : r<p.val
      · have hqq := hq.trans (if_pos h)
        have huq : (D.look j (Tape.empty _)).look r 0=(U l q).val := hqq ▸ hd l q
        have hvq : V.look r 0=(v q).val := hqq ▸ hv q
        refine ⟨?_,?_,?_,?_⟩ <;> simp [entry,col,endpoint,coord,position,pinned,pivot,op,lit,get,fst,snd,
          x,y,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay,Ty.blank,h,huq,hvq,hup]
        omega
      · have hqq := hq.trans (if_neg h)
        have huq : (D.look j (Tape.empty _)).look (r+1) 0=(U l q).val := hqq ▸ hd l q
        have hvq : V.look (r+1) 0=(v q).val := hqq ▸ hv q
        refine ⟨?_,?_,?_,?_⟩ <;> simp [entry,col,endpoint,coord,position,pinned,pivot,op,lit,get,fst,snd,
          x,y,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay,Ty.blank,h,huq,hvq,hup]
        omega
    have htab := tabulate count entry y n 5 145 cap _ (by omega) hdim he
    have hh : Tape.tab n (fun j => (bits (M i)).look j 0)=bits (M i) := by
      apply Tape.ext_look (by rfl) 0; intro j hj; change j<n at hj; rw [Tape.look_tab,if_pos hj]
    rw [hh] at htab
    have hb : LinearChartDescriptorRAM.Binary (bits (M i)) := by intro j hj; rw [Tape.look_of_lt _ _ hj]; exact (M i _).val_lt
    have hp := seq (pair hdim htab) ((LinearChartDescriptorRAM.encode_ok (bits (M i)) hb n le_rfl).mono le_rfl (show 2^n+3≤cap by omega))
    have hh := seq hp (g:=.atom .snd) (Bill.one_ok (LinearChartDescriptorRAM.word (bits (M i)) n) cap)
    rw [word_bits] at hh
    rw [Tape.look_of_lt _ _ hr]; exact hh.mono (by omega) le_rfl
  have ht := tabulate (len (.atom .snd)) row x n 3 (220*(n+1)) cap _ (by omega) hl hrow
  have h : Tape.tab n (fun i => (masks M).look i 0)=masks M := by
    apply Tape.ext_look (by rfl) 0; intro i hi; change i<n at hi; rw [Tape.look_tab,if_pos hi]
  rw [h] at ht
  exact ht.mono (by ring_nf; omega) le_rfl

end
end AdaptiveDFT.LinearAuxiliaryPivotMasksRAM


