-- Prove2me | Definitions.hex_e9.hex_56.Def_DSubmissionAdaptiveNativeLinearFreeProjectionRAM
-- name    : DSubmissionAdaptiveNativeLinearFreeProjectionRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T19:58:34.282672+00:00
-- url     : https://prove2.me/theorems/e95607ed-05c7-59ea-9180-eb1c7abe585a
-- title:
--   D module Submission.AdaptiveNative.LinearFreeProjectionRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_e3.hex_0f.Def_DSubmissionAdaptiveNativeLinearFreeMembersRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Target projection sets for a free rectangle

One bounded scatter per coordinate marks exactly the target letters. Repeated
members write the same flag. Two first-hit scans find the least present
and least absent letters used by the canonical product chart. -/

namespace AdaptiveDFT.LinearFreeProjectionRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open LinearAuxiliaryMatrixRAM (seq pair tabulate)
noncomputable section

abbrev Words := ChargedFrameBanksRAM.Words
abbrev Bits := Ty.a w
abbrev Row := p (p w w) Bits
abbrev Input := p (p w w) Words
abbrev Coord := p Input w
abbrev Hit := p Coord w
def fst {s u v : Ty} (f : Prog false s (p u v)) := f.comp (.atom .fst)
def snd {s u v : Ty} (f : Prog false s (p u v)) := f.comp (.atom .snd)
def len {s u : Ty} (f : Prog false s (Ty.a u)) := f.comp (.atom .len)
def get {s u : Ty} (f : Prog false s (Ty.a u)) (i : Prog false s w) := (f.fork i).comp (.atom .look)
def op {s : Ty} (o : NOp) (f g : Prog false s w) := (f.fork g).comp (.atom (.int o))
def lit {s : Ty} (n : ℕ) : Prog false s w := .atom (.lit n)

def entry (T : Words.T) (i r : ℕ) := ((T.look r (0,Tape.empty _)).2).look i 0
def flags (q : ℕ) (T : Words.T) (i : ℕ) := Tape.sow q T.len 0 (fun r => (entry T i r,1))
def target (T : Words.T) (i : ℕ) := (Finset.range T.len).image (entry T i)

theorem flags_read_aux (q j n : ℕ) (f : ℕ→ℕ) (hj : j<q) :
    (Tape.sow q n 0 (fun r => (f r,1))).look j 0 =
      if j∈(range n).image f then 1 else 0 := by
  induction n with
  | zero => simp [Tape.look_tab]
  | succ n ih =>
    rw [Tape.sow_succ,Finset.range_add_one,Finset.image_insert]
    by_cases h : f n=j
    · rw [h,Tape.look_set_eq _ _ _ _ (by simpa using hj)]
      simp
    · rw [Tape.look_set_ne _ _ _ _ _ (Ne.symm h),ih]
      simp [Ne.symm h]

theorem flags_read (q : ℕ) (T : Words.T) (i j : ℕ) (hj : j<q) :
    (flags q T i).look j 0=if j∈target T i then 1 else 0 := flags_read_aux q j T.len (entry T i) hj

def qword : Prog false Coord w := snd (fst (.atom .fst))
def count : Prog false Coord w := len (snd (.atom .fst))
def mark : Prog false Hit (p w w) :=
  (get (snd (get (snd (fst (.atom .fst))) (.atom .snd))) (snd (.atom .fst))).fork (lit 1)
def scatter : Prog false Coord Bits := .sow qword count mark

def first (present : Bool) (v : Tape ℕ) : ℕ → ℕ
  | 0 => v.len
  | n+1 => let z := first present v n
           if z<v.len then z else if v.look n 0=(if present then 1 else 0) then n else v.len

def result (L q : ℕ) (T : Words.T) := Tape.tab L (fun i =>
  let v := flags q T i
  ((first true v q,first false v q),v))

def step (present : Bool) : Prog false (p Bits (p w w)) w :=
  let i := fst (.atom .snd)
  let z := snd (.atom .snd)
  let atI := get (.atom .fst) i
  let N := len (.atom .fst)
  let yes := if present then (.ifz atI N i) else (.ifz atI i N)
  .ifz (op .lt z N) yes z
def scan (present : Bool) : Prog false Bits w := .loop (.atom .len) (.atom .len) (step present)
def decorate : Prog false Bits Row := ((scan true).fork (scan false)).fork (.atom .id)

/-- Each row consists of the least present and least absent letter and the
target-membership tape, in ambient coordinate order. -/
def compile : Prog false Input (Ty.a Row) := .tab (fst (.atom .fst)) (scatter.comp decorate)

theorem scan_ok (present : Bool) (v : Tape ℕ) (cap : ℕ)
    (hv : LinearChartDescriptorRAM.Binary v) (hcap : v.len+2≤cap) :
    (run (scan present) v).OK (first present v v.len) (62*(v.len+1)) cap := by
  have hF (i : ℕ) (hi : i≤v.len) : first present v i≤v.len := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hh := ih (by omega)
      by_cases he : first present v i<v.len
      · rw [first,if_pos he]; exact hh
      · rw [first,if_neg he]
        by_cases hb : v.look i 0=(if present then 1 else 0) <;> simp [hb]; omega
  have hrow (i : ℕ) (hi : i<v.len) : (run (step present) (v,i,first present v i)).OK
      (first present v (i+1)) 56 cap := by
    have hb := hv i hi
    have hbound := hF i hi.le
    by_cases h : first present v i<v.len <;>
      by_cases hz : v.look i 0=0 <;> cases present <;>
      refine ⟨?_,?_,?_,?_⟩ <;> simp [step,op,snd,fst,len,get,first,Code.run,Atom.run,NOp.run,
        Bill.pay,Bill.pass,Bill.one,Bill.word,Ty.blank,h,hz,show v.look i 0≠0 → v.look i 0=1 by omega] <;> omega
  have hn : (run (.atom .len : Prog false Bits w) v).OK v.len 1 cap := Bill.word_ok (by omega)
  have hs := Bill.native_steps_ok (v:=first present v) (f:=fun i z => run (step present) (v,i,z)) (fun _ => 56) v.len cap (by omega) hrow
  let iter (n : ℕ) := (run (.atom .len : Prog false Bits w) v).pass (fun z => Bill.steps z (fun i t => run (step present) (v,i,t)) n)
  exact ((hn.pass (f:=iter) (hn.pass hs)).pay (t:=1) (Nat.zero_le cap)).mono (by simp; omega) le_rfl

theorem compile_ok (L q : ℕ) (T : Words.T) :
    (run compile ((L,q),T)).OK (result L q T) (200*(L+1)*(q+T.len+1)) (L+q+T.len+4) := by
  let N := L+q+T.len+4
  let x : Input.T := ((L,q),T)
  have hn : (run (fst (.atom .fst) : Prog false Input w) x).OK L 3 N := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one]
  have hr (i : ℕ) (_hi : i<L) : (run (scatter.comp decorate) (x,i)).OK ((result L q T).pos ⟨i,_hi⟩)
      (130*(q+1)+50*(T.len+1)+15) N := by
    let v := flags q T i
    have hq : (run qword (x,i)).OK q 5 N := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [qword,snd,fst,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one]
    have hl : (run count (x,i)).OK T.len 5 N := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [count,len,snd,x,N,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one,Bill.word]; omega
    have he (r : ℕ) (_hr : r<T.len) : (run mark ((x,i),r)).OK (entry T i r,1) 35 N := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [mark,get,fst,snd,lit,N,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one,Bill.word]
    have hs := Bill.native_sow_ok (fun _ => 35) q T.len N 0 (by dsimp [N]; omega) (by dsimp [N]; omega) he
    have hscatter := (hq.pass (f:=fun l => (run count (x,i)).pass (fun n => Bill.sow l n 0 (fun r => run mark ((x,i),r))))
      (hl.pass hs)).pay (t:=1) (Nat.zero_le N)
    have hvlen : v.len=q := Tape.len_sow ..
    have hv : LinearChartDescriptorRAM.Binary v := by
      intro j hj
      rw [show v=flags q T i from rfl,flags_read _ _ _ _ (hvlen ▸ hj)]
      split <;> decide
    have hS (p : Bool) := scan_ok p v N hv (by rw [hvlen]; dsimp [N]; omega)
    have hdec := pair (pair (hS true) (hS false)) (g:=.atom .id) (Bill.one_ok v N)
    simp only [hvlen] at hdec
    exact (seq (f:=scatter) hscatter (g:=decorate) hdec).mono (by simp; omega) le_rfl
  exact (tabulate _ _ x L 3 _ N _ (by dsimp [N]; omega) hn (fun i hi => hr i hi)).mono
    (by ring_nf; omega) le_rfl

theorem first_spec (want : Bool) (v : Tape ℕ) (n : ℕ) (hn : n≤v.len) :
    let b := if want then 1 else 0
    let z := first want v n
    (z=v.len ∧ ∀ j<n, v.look j 0≠b) ∨
      (z<n ∧ v.look z 0=b ∧ ∀ j<z, v.look j 0≠b) := by
  induction n with
  | zero => simp [first]
  | succ n ih =>
    obtain a|a := ih (by omega)
    · obtain ⟨ha,hb⟩ := a
      rw [first,ha,if_neg (lt_irrefl _)]
      by_cases h : v.look n 0=(if want then 1 else 0)
      · rw [if_pos h]; exact Or.inr ⟨by omega,h,hb⟩
      · left
        simp only [if_neg h,true_and]
        intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt|rfl
        · exact hb j hlt
        · exact h
    · obtain ⟨hn',ha,hb⟩ := a
      rw [first,if_pos (by omega : first want v n<v.len)]
      exact Or.inr ⟨by omega,ha,hb⟩

theorem chart_heads (q : ℕ) (T : Words.T) (i : ℕ)
    (hA : ∃ j<q, j∈target T i) (ho : ∃ j<q, j∉target T i) :
    let v := flags q T i
    let a := first true v q
    let o := first false v q
    a<q ∧ a∈target T i ∧ (∀ j<a,j∉target T i) ∧ o<q ∧ o∉target T i ∧ (∀ j<o,j∈target T i) := by
  intro v a o
  have hv : v.len=q := Tape.len_sow ..
  have ha' := first_spec true v q hv.ge
  have ho' := first_spec false v q hv.ge
  simp only [ite_true,ite_false,Bool.false_eq_true] at ha' ho'
  have bit (j : ℕ) (hj : j<q) : v.look j 0=if j∈target T i then 1 else 0 := flags_read q T i j hj
  obtain hn|⟨ha,hav,ham⟩ := ha'
  · obtain ⟨j,hj,hm⟩ := hA
    exact (hn.2 j hj (by simp [bit j hj,hm])).elim
  obtain hn|⟨hz,hzv,hzm⟩ := ho'
  · obtain ⟨j,hj,hm⟩ := ho
    exact (hn.2 j hj (by simp [bit j hj,hm])).elim
  refine ⟨ha,?_,?_,hz,?_,?_⟩
  · by_contra h
    exact h (by simpa [bit _ ha] using hav)
  · intro j hj hm
    exact ham j hj (by simp [bit _ (hj.trans ha),hm])
  · intro hm
    change first false v q∈target T i at hm
    simp [bit _ hz,hm] at hzv
  · intro j hj
    by_contra hm
    exact hzm j hj (by simp [bit _ (hj.trans hz),hm])

end
end AdaptiveDFT.LinearFreeProjectionRAM


