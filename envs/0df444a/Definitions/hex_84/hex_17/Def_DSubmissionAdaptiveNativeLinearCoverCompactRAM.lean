-- Prove2me | Definitions.hex_84.hex_17.Def_DSubmissionAdaptiveNativeLinearCoverCompactRAM
-- name    : DSubmissionAdaptiveNativeLinearCoverCompactRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T18:40:59.30259+00:00
-- url     : https://prove2.me/theorems/8417a4d5-d6fc-5b4a-9368-77333fd742ef
-- title:
--   D module Submission.AdaptiveNative.LinearCoverCompactRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_b4.hex_02.Def_DSubmissionAdaptiveNativeLinearCoverRoundRAM
import Mathlib.Data.List.NodupEquivFin

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Compaction of a greedy round's pending difference tuples

Scan the separation flags in the input enumeration order. A zero flag
appends the existing tuple reference to the next bank. This setup
implementation charges each prefix copy and yields the restricted order
on exactly the remaining tuples.
-/

namespace AdaptiveDFT.LinearCoverCompactRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open LinearCoverScoreRAM (Rows DifferenceBank Pending Bank pendingTape tupleDifference tupleCoefficients)
open AdaptiveLinearCondition (Difference remaining hit filled)
open LinearCoverRoundRAM (marks)
noncomputable section

abbrev Input := p DifferenceBank (a w)
abbrev Step := p Input (p w DifferenceBank)
abbrev Append := p DifferenceBank Rows

def fst {s u v : Ty} (g : Prog false s (p u v)) := g.comp (.atom .fst)
def snd {s u v : Ty} (g : Prog false s (p u v)) := g.comp (.atom .snd)
def op {s : Ty} (o : NOp) (x y : Prog false s w) := (x.fork y).comp (.atom (.int o))
def get {s t : Ty} (g : Prog false s (a t)) (i : Prog false s w) := (g.fork i).comp (.atom .look)
def len {s t : Ty} (g : Prog false s (a t)) := g.comp (.atom .len)
def readOrAppend : Prog false (p Append w) Rows :=
  let prev := fst (.atom .fst)
  .ifz (op .lt (.atom .snd) (len prev)) (snd (.atom .fst)) (get prev (.atom .snd))
def append : Prog false Append DifferenceBank :=
  .tab (op .add (len (.atom .fst)) (.atom (.lit 1))) readOrAppend
def takeArgs : Prog false Step Append :=
  .fork (snd (.atom .snd)) (get (fst (.atom .fst)) (fst (.atom .snd)))
def mark : Prog false Step w := get (snd (.atom .fst)) (fst (.atom .snd))
def step : Prog false Step DifferenceBank :=
  .ifz mark (takeArgs.comp append) (snd (.atom .snd))
def empty : Prog false Input DifferenceBank :=
  .tab (.atom (.lit 0)) (get (fst (.atom .fst)) (.atom .snd))
def compact : Prog false Input DifferenceBank := .loop (len (.atom .fst)) empty step

def allRows {s b : ℕ} {U : Finset (Difference s b)} (order : Fin U.card ≃ U) :=
  List.ofFn fun i => (order i).val
def keep {s b : ℕ} (U : Finset (Difference s b)) (z : Difference s b) : Bool :=
  by classical exact decide (z ∉ hit U)
def kept {s b : ℕ} {U : Finset (Difference s b)} (order : Fin U.card ≃ U) (n : ℕ) :=
  ((allRows order).take n).filter (keep U)
def toBank {s b : ℕ} (L : List (Difference s b)) : Pending :=
  ⟨L.length,fun i => tupleDifference (L.get i)⟩

theorem kept_step {s b : ℕ} {U : Finset (Difference s b)} (order : Fin U.card ≃ U) (i : ℕ) (hi : i<U.card) :
    kept order (i+1) = if (order ⟨i,hi⟩).val ∈ hit U then kept order i
      else kept order i ++ [(order ⟨i,hi⟩).val] := by
  classical
  unfold kept
  rw [List.take_succ_eq_append_getElem (show i<(allRows order).length by simpa [allRows] using hi),List.filter_append]
  by_cases hm : (order ⟨i,hi⟩).val ∈ hit U <;> simp [allRows,keep,hm]

theorem kept_mem {s b : ℕ} {U : Finset (Difference s b)} (order : Fin U.card ≃ U) (z : Difference s b) :
    z ∈ kept order U.card ↔ z ∈ remaining U := by
  classical
  have hall : z ∈ allRows order ↔ z ∈ U := by
    rw [allRows,List.mem_ofFn]
    exact ⟨fun ⟨i,hi⟩ => hi ▸ (order i).property,fun hz =>
      ⟨order.symm ⟨z,hz⟩,congrArg Subtype.val (order.apply_symm_apply ⟨z,hz⟩)⟩⟩
  have hn : (allRows order).length=U.card := by simp [allRows]
  unfold kept
  rw [show (allRows order).take U.card = allRows order by rw [←hn,List.take_length]]
  simp only [List.mem_filter,keep,decide_eq_true_eq,hall,remaining,mem_sdiff]

theorem keepOrder {s b : ℕ} {U : Finset (Difference s b)} (order : Fin U.card ≃ U) :
    (kept order U.card).Nodup := by
  have ha : (allRows order).Nodup := List.nodup_ofFn.mpr (Subtype.val_injective.comp order.injective)
  exact ha.take.filter _

def restricted {s b : ℕ} {U : Finset (Difference s b)} (order : Fin U.card ≃ U) :
    Fin (kept order U.card).length ≃ remaining U := by
  classical
  exact ((keepOrder order).getEquiv _).trans (Equiv.subtypeEquivRight (kept_mem order))

theorem kept_length {s b : ℕ} {U : Finset (Difference s b)} (order : Fin U.card ≃ U) :
    (kept order U.card).length=(remaining U).card := by
  simpa using Fintype.card_congr (restricted order)

/-- The next physical order is induced by the supplied input order. -/
def nextOrder {s b : ℕ} {U : Finset (Difference s b)} (order : Fin U.card ≃ U) :
    Fin (remaining U).card ≃ remaining U :=
  (finCongr (kept_length order).symm).trans (restricted order)

theorem bank_eq {s b : ℕ} {U : Finset (Difference s b)} (order : Fin U.card ≃ U) :
    toBank (kept order U.card)=pendingTape (nextOrder order) := by
  apply Tape.ext_look (kept_length order) (Tape.empty _)
  intro i hi
  have hi' : i<(remaining U).card := by rw [←kept_length order]; exact hi
  rw [Tape.look_of_lt _ _ hi,Tape.look_of_lt _ _ hi']
  rfl

theorem seq {s t u : Ty} {f : Prog false s t} {g : Prog false t u}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (run f x).OK y k cap)
    (hg : (run g y).OK z l cap) : (run (f.comp g) x).OK z (k+l+1) cap :=
  (hf.pass hg).pay (Nat.zero_le cap)
theorem pair {s t u : Ty} {f : Prog false s t} {g : Prog false s u}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (run f x).OK y k cap)
    (hg : (run g x).OK z l cap) : (run (f.fork g) x).OK (y,z) (k+(l+1)) cap :=
  hf.pass (hg.pass (Bill.one_ok _ _))

theorem append_ok {s b : ℕ} (L : List (Difference s b)) (z : Difference s b) (cap : ℕ)
    (hc : L.length+1≤cap) :
    (run append (toBank L,tupleDifference z)).OK (toBank (L++[z])) (42*(L.length+2)) cap := by
  let X : Append.T := (toBank L,tupleDifference z)
  let target := toBank (L++[z])
  have hlen : (run (op .add (len (.atom .fst)) (.atom (.lit 1)) : Prog false Append w) X).OK (L.length+1) 8 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [op,len,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay,X,toBank]
    omega
  have hr (i : ℕ) (hi : i<L.length+1) : (run readOrAppend (X,i)).OK (target.look i (Tape.empty _)) 32 cap := by
    have hit : i<target.len := by simpa [target,toBank] using hi
    rw [Tape.look_of_lt _ _ hit]
    by_cases hlt : i<L.length
    · have he : (target.pos ⟨i,hit⟩) = (toBank L).look i (Tape.empty _) := by
        rw [Tape.look_of_lt _ _ hlt]
        change i < (L++[z]).length at hit
        change tupleDifference ((L++[z])[i]'hit) = tupleDifference (L[i]'hlt)
        exact congrArg tupleDifference (List.getElem_append_left (bs:=[z]) hlt)
      rw [he]
      refine ⟨?_,?_,?_,?_⟩ <;> simp [readOrAppend,op,fst,snd,len,get,Code.run,Atom.run,NOp.run,Ty.blank,
        Bill.one,Bill.word,Bill.pass,Bill.pay,X,toBank,hlt]
      omega
    · have heq : i=L.length := by omega
      have he : (target.pos ⟨i,hit⟩) = tupleDifference z := by
        change i < (L++[z]).length at hit
        change tupleDifference ((L++[z])[i]'hit)=tupleDifference z
        subst i
        simp
      rw [he]
      refine ⟨?_,?_,?_,?_⟩ <;> simp [readOrAppend,op,fst,snd,len,get,Code.run,Atom.run,NOp.run,
        Bill.one,Bill.word,Bill.pass,Bill.pay,X,toBank,hlt]
      omega
  have ht := Bill.tab_ok (fun _ => 32) _ cap Rows.blank hc hr
  have hh := (hlen.pass (f:=fun n => Bill.tab n Rows.blank (fun i => run readOrAppend (X,i))) ht).pay (t:=1) (Nat.zero_le cap)
  have heq : (Tape.tab (L.length+1) fun i => target.look i (Tape.empty _))=target := by
    apply Tape.ext_look (by simp [target,toBank]) (Tape.empty _)
    intro i hi
    change i<L.length+1 at hi
    rw [Tape.look_tab,if_pos hi]
  rw [heq] at hh
  exact hh.mono (by simp; omega) le_rfl

/-- Compact arbitrary input orders using only the actual separation flags. -/
theorem compact_ok {s b : ℕ} (U : Finset (Difference s b)) (order : Fin U.card ≃ U) :
    (run compact (pendingTape order,marks order)).OK (pendingTape (nextOrder order))
      (100*(U.card+1)^2) (U.card+2) := by
  classical
  let X : Input.T := (pendingTape order,marks order)
  let cap := U.card+2
  let state (i : ℕ) := toBank (kept order i)
  have hstep (i : ℕ) (hi : i<U.card) :
      (run step (X,i,state i)).OK (state (i+1)) (68*(U.card+2)) cap := by
    let L := kept order i
    let z := (order ⟨i,hi⟩).val
    have hn : L.length ≤ i := (List.length_filter_le ..).trans (List.length_take_le ..)
    have hz : (pendingTape order).look i (Tape.empty _)=tupleDifference z := Tape.look_of_lt _ _ hi
    have hm : (marks order).look i 0 = if z ∈ hit U then 1 else 0 := Tape.look_of_lt _ _ hi
    have hflag : (run mark (X,i,state i)).OK (if z ∈ hit U then 1 else 0) 10 cap := by
      refine ⟨?_,?_,?_,?_⟩ <;> simp [mark,get,fst,snd,X,Code.run,Atom.run,Ty.blank,Bill.one,Bill.pass,Bill.pay,hm]
    let branch (q : ℕ) := if q=0 then run (takeArgs.comp append) (X,i,state i) else run (snd (.atom .snd) :
      Prog false Step DifferenceBank) (X,i,state i)
    have hbody : (branch (if z ∈ hit U then 1 else 0)).OK (state (i+1)) (42*(i+2)+19) cap := by
      by_cases hs : z ∈ hit U
      · have he : state (i+1)=state i := by
          dsimp [state]; rw [kept_step order i hi,if_pos hs]
        rw [he]
        simp only [branch,if_pos hs,one_ne_zero,ite_false]
        refine ⟨rfl,?_,?_,?_⟩ <;> simp [snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
      · have he : state (i+1)=toBank (L++[z]) := by
          dsimp [state]; rw [kept_step order i hi,if_neg hs]
        rw [he]
        simp only [branch,if_neg hs,ite_true]
        have ha : (run takeArgs (X,i,state i)).OK (toBank L,tupleDifference z) 16 cap := by
          refine ⟨?_,?_,?_,?_⟩ <;> simp [takeArgs,get,fst,snd,X,Code.run,Atom.run,Ty.blank,Bill.one,Bill.pass,Bill.pay,hz]
          rfl
        exact (seq ha (append_ok L z cap (by dsimp [cap]; omega))).mono (by omega) le_rfl
    exact ((hflag.pass (f:=branch) hbody).pay (t:=1) (Nat.zero_le cap)).mono (by omega) le_rfl
  have hi : (run empty X).OK (state 0) 6 cap := by
    refine ⟨?_,?_,?_,?_⟩ <;> simp [empty,Code.run,Atom.run,Bill.word,Bill.tab,Bill.sow,Bill.steps,Bill.one,Bill.pass,Bill.pay]
    exact Tape.ext_look (by simp [state,toBank,kept]) (Tape.empty _) fun i hi => by simp at hi
  have hlen : (run (len (.atom .fst) : Prog false Input w) X).OK U.card 3 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [len,Code.run,Atom.run,Bill.word,Bill.one,Bill.pass,Bill.pay,X,pendingTape,cap]
  have loop := Bill.native_steps_ok (v:=state) (f:=fun i v => run step (X,i,v)) (fun _ => 68*(U.card+2)) U.card cap (by dsimp [cap]; omega) hstep
  have done := (hlen.pass (f:=fun n => (run empty X).pass (fun y => Bill.steps y (fun i v => run step (X,i,v)) n))
    (hi.pass loop)).pay (t:=1) (Nat.zero_le cap)
  rw [←bank_eq order]
  apply done.mono _ le_rfl
  simp
  ring_nf
  omega

abbrev AdvanceOutput := p Rows DifferenceBank
def gather : Prog false (p LinearCoverRoundRAM.Output DifferenceBank) AdvanceOutput :=
  .fork (fst (.atom .fst)) ((Code.fork (.atom .snd) (snd (.atom .fst))).comp compact)

/-- Execute the complete colouring pass and produce the next pending bank. -/
def advance : Prog false LinearCoverRoundRAM.Input AdvanceOutput :=
  (Code.fork LinearCoverRoundRAM.colour (.atom .snd)).comp gather

def roundWork (s b n : ℕ) := LinearCoverChoiceRAM.passWork s b n + 30*(s+1)*(b+1) +
  (n+1)*(150*(s+1)*(b+1)+35) + 100*(n+1)^2 + 40

theorem roundWork_mono (s b : ℕ) {m n : ℕ} (h : m ≤ n) : roundWork s b m ≤ roundWork s b n := by
  unfold roundWork LinearCoverChoiceRAM.passWork
  gcongr

theorem fillCap_mono (s b : ℕ) {m n : ℕ} (h : m ≤ n) :
    LinearCoverChoiceRAM.fillCap s b m ≤ LinearCoverChoiceRAM.fillCap s b n := by
  unfold LinearCoverChoiceRAM.fillCap LinearCoverScoreRAM.totalCap
  gcongr

theorem advance_ok {s b : ℕ} (U : Finset (Difference s b)) (order : Fin U.card ≃ U) :
    (run advance ((s,b),pendingTape order)).OK (tupleCoefficients (filled U),pendingTape (nextOrder order))
      (roundWork s b U.card) (LinearCoverChoiceRAM.fillCap s b U.card) := by
  let X : LinearCoverRoundRAM.Input.T := ((s,b),pendingTape order)
  let C := tupleCoefficients (filled U)
  let T := marks order
  let D := pendingTape order
  let cap := LinearCoverChoiceRAM.fillCap s b U.card
  let out : (p LinearCoverRoundRAM.Output DifferenceBank).T := ((C,T),D)
  have hs : U.card+2≤cap := by dsimp [cap,LinearCoverChoiceRAM.fillCap,LinearCoverScoreRAM.totalCap]; omega
  have hc := pair (g:=(.atom .snd : Prog false LinearCoverRoundRAM.Input DifferenceBank)) (x:=X)
    (LinearCoverRoundRAM.colour_ok U order) (Bill.one_ok D cap)
  have hf : (run (fst (.atom .fst) : Prog false (p LinearCoverRoundRAM.Output DifferenceBank) Rows) out).OK C 3 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hm : (run (snd (.atom .fst) : Prog false (p LinearCoverRoundRAM.Output DifferenceBank) (a w)) out).OK T 3 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have ha := pair (f:=(.atom .snd : Prog false (p LinearCoverRoundRAM.Output DifferenceBank) DifferenceBank)) (x:=out)
    (Bill.one_ok D cap) hm
  exact (seq hc (pair hf (seq ha ((compact_ok U order).mono le_rfl hs)))).mono (by dsimp [roundWork]; omega) le_rfl

end
end AdaptiveDFT.LinearCoverCompactRAM


