-- Prove2me | Definitions.hex_6b.hex_5a.Def_DSubmissionAdaptiveNativeTapeConcatRAM
-- name    : DSubmissionAdaptiveNativeTapeConcatRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T20:21:08.678012+00:00
-- url     : https://prove2.me/theorems/6b5a5a20-c07b-5751-bf06-344ff52f3a75
-- title:
--   D module Submission.AdaptiveNative.TapeConcatRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_64.hex_f7.Def_DSubmissionAdaptiveNativeLinearAuxiliaryMatrixRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Concatenate tape fragments during rectangle planning

Every fragment uses the existing zero-based tape convention. Concatenation
copies records, so its bill is independent of the sizes of the chart tapes
stored inside those records.
-/

namespace AdaptiveDFT.TapeConcatRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open LinearAuxiliaryMatrixRAM (seq tabulate)
noncomputable section

def fst {s u v : Ty} (c : Prog false s (p u v)) := c.comp (.atom .fst)
def snd {s u v : Ty} (c : Prog false s (p u v)) := c.comp (.atom .snd)
def len {s t : Ty} (c : Prog false s (a t)) := c.comp (.atom .len)
def get {s t : Ty} (c : Prog false s (a t)) (i : Prog false s w) := (c.fork i).comp (.atom .look)
def op {s : Ty} (o : NOp) (c d : Prog false s w) := (c.fork d).comp (.atom (.int o))

def appended {α : Type*} (z : α) (S T : Tape α) : Tape α :=
  Tape.tab (S.len+T.len) fun i => if i<S.len then S.look i z else T.look (i-S.len) z

def size {t : Ty} : Prog false (p (a t) (a t)) w := op .add (len (.atom .fst)) (len (.atom .snd))
def cell {t : Ty} : Prog false (p (p (a t) (a t)) w) t :=
  let S := fst (.atom .fst)
  let T := snd (.atom .fst)
  let i : Prog false (p (p (a t) (a t)) w) w := .atom .snd
  .ifz (op .lt i (len S)) (get T (op .sub i (len S))) (get S i)

def append {t : Ty} : Prog false (p (a t) (a t)) (a t) := .tab size cell

theorem append_ok {t : Ty} (S T : Tape t.T) :
    (run append (S,T)).OK (appended t.blank S T) (70*(S.len+T.len+1)) (S.len+T.len+2) := by
  let C := S.len+T.len+2
  have hC : S.len+T.len≤C := by unfold C; omega
  have hsize : (run size (S,T)).OK (S.len+T.len) 13 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;>
      simp [size,op,len,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay,hC]
  have hrow (i : ℕ) (hi : i<S.len+T.len) : (run cell ((S,T),i)).OK
      (if i<S.len then S.look i t.blank else T.look (i-S.len) t.blank) 58 C := by
    by_cases hh : i<S.len <;> refine ⟨?_,?_,?_,?_⟩ <;>
      simp [cell,get,fst,snd,len,op,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay,hh]
    all_goals unfold C; omega
  exact (tabulate size cell (S,T) _ 13 58 C _ hC hsize hrow).mono (by omega) le_rfl

theorem appended_left {α : Type*} (z : α) (S T : Tape α) (i : ℕ) (hi : i<S.len) :
    (appended z S T).look i z=S.look i z := by
  simp [appended,Tape.look_tab,hi,show i<S.len+T.len by omega]

theorem appended_right {α : Type*} (z : α) (S T : Tape α) (i : ℕ) (hi : i<T.len) :
    (appended z S T).look (S.len+i) z=T.look i z := by
  simp [appended,Tape.look_tab,show S.len+i<S.len+T.len by omega]

def prefixTape {α : Type*} (z : α) (parts : Tape (Tape α)) : ℕ → Tape α
  | 0 => Tape.empty _
  | i+1 => appended z (prefixTape z parts i) (parts.look i (Tape.empty _))

theorem prefix_len {α : Type*} (z : α) (parts : Tape (Tape α)) (i : ℕ) :
    (prefixTape z parts i).len=∑ j ∈ range i, (parts.look j (Tape.empty _)).len := by
  induction i with
  | zero => rfl
  | succ i ih => rw [prefixTape,sum_range_succ]; exact congrArg (·+(parts.look i (Tape.empty _)).len) ih

/-- Sum a value over the occupied records of a tape. -/
def sumRead {α A : Type*} [AddCommMonoid A] (z : α) (P : Tape α) (value : α → A) : A :=
  ∑ i ∈ range P.len, value (P.look i z)

theorem sumRead_tab {α A : Type*} [AddCommMonoid A] (z : α) (n : ℕ) (P : ℕ → α) (value : α → A) :
    sumRead z (Tape.tab n P) value=∑ i ∈ range n, value (P i) := by
  exact sum_congr rfl fun i hi => congrArg value (by rw [Tape.look_tab,if_pos (mem_range.mp hi)])

theorem sumRead_append {α A : Type*} [AddCommMonoid A] (z : α) (S T : Tape α) (value : α → A) :
    sumRead z (appended z S T) value = sumRead z S value+sumRead z T value := by
  change (∑ i ∈ range (S.len+T.len), value ((appended z S T).look i z)) = _
  rw [sum_range_add]
  congr 1
  · exact sum_congr rfl fun i hi => congrArg value (appended_left z S T i (mem_range.mp hi))
  · exact sum_congr rfl fun i hi => congrArg value (appended_right z S T i (mem_range.mp hi))

theorem sumRead_prefix {α A : Type*} [AddCommMonoid A] (z : α) (T : Tape (Tape α))
    (value : α → A) (n : ℕ) :
    sumRead z (prefixTape z T n) value = ∑ i ∈ range n, sumRead z (T.look i (Tape.empty _)) value := by
  induction n with
  | zero =>
    change (∑ i ∈ range 0, value ((Tape.empty α).look i z)) = _
    simp only [range_zero,sum_empty]
  | succ n ih => rw [prefixTape,sumRead_append,ih,sum_range_succ]

def pushArgs {t : Ty} : Prog false (p (a (a t)) (p w (a t))) (p (a t) (a t)) :=
  (snd (.atom .snd)).fork (get (.atom .fst) (fst (.atom .snd)))

/-- Concatenate all layers in their compiled enumeration order. -/
def flatten {t : Ty} : Prog false (a (a t)) (a t) :=
  .loop (.atom .len) (get (.atom .id) (.atom .len)) (pushArgs.comp append)

theorem prefix_mono {α : Type*} (z : α) (parts : Tape (Tape α)) : Monotone (fun i => (prefixTape z parts i).len) := by
  apply monotone_nat_of_le_succ
  intro i
  change (prefixTape z parts i).len ≤ (prefixTape z parts i).len+(parts.look i (Tape.empty _)).len
  omega

theorem prefix_read {α : Type*} (z : α) (parts : Tape (Tape α)) {n i j : ℕ} (hi : i<n)
    (hj : j<(parts.look i (Tape.empty _)).len) :
    (prefixTape z parts n).look ((prefixTape z parts i).len+j) z = (parts.look i (Tape.empty _)).look j z := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h|h
    · subst i
      exact appended_right z _ _ j hj
    · have hb := prefix_mono z parts (show i+1≤n by omega)
      change (prefixTape z parts i).len+(parts.look i (Tape.empty _)).len≤(prefixTape z parts n).len at hb
      rw [prefixTape,appended_left _ _ _ _ (by omega)]
      exact ih h

theorem prefix_index {α : Type*} (z : α) (parts : Tape (Tape α)) {n i : ℕ}
    (hi : i<(prefixTape z parts n).len) :
    ∃ l<n, ∃ j<(parts.look l (Tape.empty _)).len, i=(prefixTape z parts l).len+j := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    by_cases h : i<(prefixTape z parts n).len
    · obtain ⟨l,hl,j,hj,he⟩ := ih h
      exact ⟨l,by omega,j,hj,he⟩
    · change i<(prefixTape z parts n).len+(parts.look n (Tape.empty _)).len at hi
      exact ⟨n,Nat.lt_succ_self _,i-(prefixTape z parts n).len,by omega,by omega⟩

theorem flatten_ok {t : Ty} (P : Tape (Tape t.T)) :
    let N := (prefixTape t.blank P P.len).len
    (run flatten P).OK (prefixTape t.blank P P.len) (100*(N+1)*(P.len+1)) (N+P.len+3) := by
  let N := (prefixTape t.blank P P.len).len
  let C := N+P.len+3
  let v := prefixTape t.blank P
  let a : Prog false (Ty.a (Ty.a t)) (Ty.a t) := get (.atom .id) (.atom .len)
  let b : Prog false (p (Ty.a (Ty.a t)) (p w (Ty.a t))) (Ty.a t) := pushArgs.comp append
  have hN : P.len≤C := by unfold C; omega
  have hinit : (run a P).OK (v 0) 5 C := by
    refine ⟨?_,?_,?_,?_⟩ <;>
      simp [a,get,Code.run,Atom.run,Bill.one,Bill.word,Bill.pass,Bill.pay,v,prefixTape,Ty.blank,hN,Tape.look_of_le]
  have hrows (i : ℕ) (hi : i<P.len) : (run b (P,i,v i)).OK (v (i+1)) (90*(N+1)) C := by
    have hargs : (run (pushArgs (t:=t)) (P,i,v i)).OK (v i,P.look i (Tape.empty _)) 12 C := by
      refine ⟨rfl,?_,?_,?_⟩ <;>
        simp [pushArgs,get,fst,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
    have hw := prefix_mono t.blank P (show i+1≤P.len by omega)
    change (v i).len+(P.look i (Tape.empty _)).len≤N at hw
    have h := (append_ok (t:=t) (v i) (P.look i (Tape.empty _))).mono le_rfl (show _≤C by unfold C; omega)
    exact (seq hargs h).mono (by omega) le_rfl
  have hs := Bill.native_steps_ok (v:=v) (f:=fun i x => run b (P,i,x)) (fun _ => 90*(N+1)) P.len C hN hrows
  have hlen : (run (.atom .len : Prog false (Ty.a (Ty.a t)) w) P).OK P.len 1 C := Bill.word_ok hN
  let tail (n : ℕ) := (run a P).pass (fun u => Bill.steps u (fun i x => run b (P,i,x)) n)
  have h := ((hlen.pass (f:=tail) (hinit.pass hs)).pay (t:=1) (Nat.zero_le C))
  change (run flatten P).OK _ _ _ at h
  refine h.mono ?_ le_rfl
  change _≤100*(N+1)*(P.len+1)
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_id]
  ring_nf
  omega

end
end AdaptiveDFT.TapeConcatRAM


