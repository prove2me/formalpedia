-- Prove2me | Definitions.hex_7e.hex_cc.Def_DSubmissionAdaptiveNativeLinearCoverFamilyRAM
-- name    : DSubmissionAdaptiveNativeLinearCoverFamilyRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T18:39:07.845324+00:00
-- url     : https://prove2.me/theorems/7eccfe06-09b1-5ef4-a073-5c141a20b5f4
-- title:
--   D module Submission.AdaptiveNative.LinearCoverFamilyRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_7d.hex_c6.Def_DSubmissionAdaptiveNativeLinearCoverInitialRAM
import Definitions.hex_b4.hex_02.Def_DSubmissionAdaptiveNativeLinearCoverRoundRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Round count and ordered colour history -/

namespace AdaptiveDFT.LinearCoverFamilyRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open LinearCoverScoreRAM (Rows DifferenceBank pendingTape tupleCoefficients)
open AdaptiveLinearCondition (Difference filled rounds roundBudget)
noncomputable section

abbrev Colours := a Rows
abbrev AppendInput := p Colours Rows
abbrev Sizes := p w w

def fst {u v t : Ty} (f : Prog false u (p v t)) := Code.comp f (.atom .fst)
def snd {u v t : Ty} (f : Prog false u (p v t)) := Code.comp f (.atom .snd)
def len {u v : Ty} (f : Prog false u (a v)) := Code.comp f (.atom .len)
def lit {u : Ty} (n : ℕ) : Prog false u w := .atom (.lit n)
def op {u : Ty} (o : NOp) (f g : Prog false u w) :=
  Code.comp (.fork f g) (.atom (.int o))
def get {u v : Ty} (f : Prog false u (a v)) (i : Prog false u w) :=
  Code.comp (.fork f i) (.atom .look)
def old : Prog false (p AppendInput w) Colours := fst (.atom .fst)
def fresh : Prog false (p AppendInput w) Rows := snd (.atom .fst)
def size : Prog false AppendInput w := op .add (len (.atom .fst)) (lit 1)
def cell : Prog false (p AppendInput w) Rows :=
  .ifz (op .lt (.atom .snd) (len old)) fresh (get old (.atom .snd))

/-- Append the new colouring, copying only references to earlier rounds. -/
def append : Prog false AppendInput Colours := .tab size cell

/-- The encoded greedy colourings before round `n`. -/
def history {s b : ℕ} (U : Finset (Difference s b)) (n : ℕ) : Colours.T :=
  Tape.tab n fun i => tupleCoefficients (filled (rounds U i))

theorem pair {u v t : Ty} {f : Prog false u v} {g : Prog false u t}
    {x : u.T} {y : v.T} {z : t.T} {a b cap : ℕ} (hf : (run f x).OK y a cap)
    (hg : (run g x).OK z b cap) : (run (f.fork g) x).OK (y,z) (a+(b+1)) cap :=
  hf.pass (hg.pass (Bill.one_ok _ cap))

theorem seq {u v t : Ty} {f : Prog false u v} {g : Prog false v t}
    {x : u.T} {y : v.T} {z : t.T} {a b cap : ℕ} (hf : (run f x).OK y a cap)
    (hg : (run g y).OK z b cap) : (run (f.comp g) x).OK z (a+b+1) cap :=
  (hf.pass hg).pay (Nat.zero_le cap)

theorem append_ok {s b : ℕ} (U : Finset (Difference s b)) (n cap : ℕ)
    (hCap : n+2 ≤ cap) :
    (run append (history U n,tupleCoefficients (filled (rounds U n)))).OK
      (history U (n+1)) (60*(n+2)) cap := by
  let v := tupleCoefficients (filled (rounds U n))
  let y : AppendInput.T := (history U n,v)
  have hsize : (run size y).OK (n+1) 9 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp [size,history,op,len,lit,y,run,Code.run,Atom.run,NOp.run,
        Bill.one,Bill.word,Bill.pass,Bill.pay]
    omega
  have hcell (i : ℕ) (hi : i<n+1) :
      (run cell (y,i)).OK (tupleCoefficients (filled (rounds U i))) 35 cap := by
    have hc : 1 ≤ cap := by omega
    have hn : n ≤ cap := by omega
    by_cases h : i<n
    · refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [cell,old,fresh,op,len,get,fst,snd,y,history,run,Code.run,Atom.run,NOp.run,
          Bill.one,Bill.word,Bill.pass,Bill.pay,Tape.look_tab,h,hc,hn]
    · have he : i=n := by omega
      subst i
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [cell,old,fresh,op,len,get,fst,snd,y,v,history,run,Code.run,Atom.run,NOp.run,
          Bill.one,Bill.word,Bill.pass,Bill.pay,hn]
  have htab := Bill.tab_ok (fun _ => 35) (n+1) cap (Tape.empty (Tape ℕ)) (by omega) hcell
  have h := (hsize.pass (f := fun m => Bill.tab m (Tape.empty (Tape ℕ))
    (fun i => run cell (y,i))) htab).pay (t := 1) (Nat.zero_le cap)
  exact h.mono (by simp; omega) le_rfl

def powArgs : Prog false Sizes (p w w) := .fork (lit 2) (.atom .fst)
def bitCount : Prog false Sizes w := op .mul (.atom .fst) (.atom .snd)

/-- Compute the deterministic bound `2^s*(s*b+1)` on greedy passes. -/
def budget : Prog false Sizes w :=
  op .mul (.comp powArgs LinearCoverInitialRAM.power) (op .add bitCount (lit 1))

theorem budget_ok (s b cap : ℕ) (hcap : s+2 ≤ cap) (hR : roundBudget b s ≤ cap) :
    (run budget (s,b)).OK (roundBudget b s) (20*(s+1)+32) cap := by
  have hPos : 0 < 2^s := Nat.two_pow_pos _
  have hP : 2^s ≤ cap :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hR
  have hB : s*b+1 ≤ cap := by
    rw [roundBudget, Nat.mul_comm] at hR
    exact (Nat.le_mul_of_pos_right _ hPos).trans hR
  have ha : (run powArgs (s,b)).OK (2,s) 3 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp [powArgs, lit, run, Code.run, Atom.run, Bill.one, Bill.word, Bill.pass]
    omega
  have hs := seq ha (LinearCoverInitialRAM.power_ok 2 s cap (by decide) (by omega) hP)
  have hN : (run bitCount (s,b)).OK (s*b) 5 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp [bitCount, op, run, Code.run, Atom.run, NOp.run,
        Bill.one,Bill.word,Bill.pass,Bill.pay]
    omega
  have h1 : (run (lit 1 : Prog false Sizes w) (s,b)).OK 1 1 cap :=
    Bill.word_ok (by omega)
  have hsum := seq (pair hN h1) (g := .atom (.int .add)) (Bill.word_ok hB)
  exact (seq (pair hs hsum) (g := .atom (.int .mul)) (Bill.word_ok hR)).mono
    (by omega) le_rfl

abbrev Stage := p DifferenceBank Colours
abbrev FamilyInput := p Sizes DifferenceBank
abbrev Iteration := p FamilyInput (p w Stage)
abbrev Completed := p (p Rows DifferenceBank) Colours

def initialHistory : Prog false FamilyInput Colours :=
  .tab (lit 0) (.tab (lit 0) (.tab (lit 0) (lit 0)))
def start : Prog false FamilyInput Stage := .fork (.atom .snd) initialHistory
def state : Prog false Iteration Stage := snd (.atom .snd)
def roundArgs : Prog false Iteration LinearCoverRoundRAM.Input :=
  .fork (fst (.atom .fst)) (fst state)
def advanceWithHistory (step : Prog false LinearCoverRoundRAM.Input (p Rows DifferenceBank)) :
    Prog false Iteration Completed := .fork (.comp roundArgs step) (snd state)
def appendAndKeep : Prog false Completed Stage :=
  .fork (snd (.atom .fst)) (.comp (.fork (.atom .snd) (fst (.atom .fst))) append)
def advanceStage (step : Prog false LinearCoverRoundRAM.Input (p Rows DifferenceBank)) :
    Prog false Iteration Stage := .comp (advanceWithHistory step) appendAndKeep
def stages : Prog false FamilyInput w := .comp (.atom .fst) budget

/-- Apply a complete round once per stage and collect the colourings in
their original order. The step returns both the colouring and next bank. -/
def iterate (step : Prog false LinearCoverRoundRAM.Input (p Rows DifferenceBank)) :
    Prog false FamilyInput Colours :=
  snd (.loop stages start (advanceStage step))

theorem emptyHistory_ok {s b : ℕ} (U : Finset (Difference s b)) (x : FamilyInput.T)
    (cap : ℕ) : (run initialHistory x).OK (history U 0) 4 cap := by
  have he : history U 0 = Tape.empty (Tape (Tape ℕ)) := by
    apply Tape.ext_look (by rfl) (Tape.empty (Tape ℕ))
    intro i hi
    change i<0 at hi
    omega
  rw [he]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [initialHistory, lit, run, Code.run, Atom.run, Bill.tab, Bill.sow,
      Bill.steps, Bill.word, Bill.one, Bill.pass, Bill.pay, Ty.blank, Tape.tab, Tape.empty]
  funext i
  exact Fin.elim0 i

set_option maxHeartbeats 500000 in
theorem iterate_ok {s b : ℕ} (U : Finset (Difference s b))
    (order : ∀ n, Fin (rounds U n).card ≃ rounds U n)
    (step : Prog false LinearCoverRoundRAM.Input (p Rows DifferenceBank))
    (C cap : ℕ) (hcap : s+2 ≤ cap) (hRounds : roundBudget b s+2 ≤ cap)
    (hstep : ∀ j<roundBudget b s,
      (run step ((s,b),pendingTape (order j))).OK
        (tupleCoefficients (filled (rounds U j)),pendingTape (order (j+1))) C cap) :
    (run (iterate step) ((s,b),pendingTape (order 0))).OK (history U (roundBudget b s))
      (roundBudget b s * (C+60*(roundBudget b s+2)+37)+20*(s+1)+60) cap := by
  let R := roundBudget b s
  let x : FamilyInput.T := ((s,b),pendingTape (order 0))
  let Y (i : ℕ) : Stage.T := (pendingTape (order i),history U i)
  let f (i : ℕ) (y : Stage.T) := run (advanceStage step) (x,i,y)
  have hb (i : ℕ) (hi : i<R) : (f i (Y i)).OK (Y (i+1)) (C+60*(R+2)+29) cap := by
    let y : Iteration.T := (x,i,Y i)
    let curr := tupleCoefficients (filled (rounds U i))
    let pending := pendingTape (order (i+1))
    let z : Completed.T := ((curr,pending),history U i)
    have hA : (run roundArgs y).OK ((s,b),pendingTape (order i)) 11 cap := by
      refine ⟨rfl, ?_, ?_, ?_⟩ <;>
        simp [roundArgs,state,fst,snd,y,Y,run,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
    have hH : (run (snd state) y).OK (history U i) 5 cap := by
      refine ⟨rfl, ?_, ?_, ?_⟩ <;>
        simp [state,snd,y,Y,run,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
    have hFirst := pair (seq hA (hstep i hi)) hH
    have hP : (run (snd (.atom .fst) : Prog false Completed DifferenceBank) z).OK pending 3 cap := by
      refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [snd,z,run,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
    have hAppendInput :
        (run (.fork (.atom .snd) (fst (.atom .fst)) : Prog false Completed AppendInput) z).OK
          (history U i,curr) 5 cap := by
      refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [fst,z,run,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
    have hiCap : i+2 ≤ cap := by omega
    have hLast := pair hP (seq hAppendInput (append_ok U i cap hiCap))
    exact (seq hFirst hLast).mono (by omega) le_rfl
  have hs := Bill.native_steps_ok (v := Y) (f := f)
    (fun _ => C+60*(R+2)+29) R cap (by omega) hb
  have hd : (run (.atom .fst : Prog false FamilyInput Sizes) x).OK (s,b) 1 cap :=
    Bill.one_ok _ _
  have hN := seq hd (budget_ok s b cap hcap (show R≤cap by omega))
  have hD : (run (.atom .snd : Prog false FamilyInput DifferenceBank) x).OK
      (pendingTape (order 0)) 1 cap := Bill.one_ok _ _
  have hI := pair hD (emptyHistory_ok U x cap)
  let go (n : ℕ) := (run start x).pass (fun y => Bill.steps y f n)
  have hLoop := (hN.pass (f := go) (hI.pass hs)).pay (t := 1) (Nat.zero_le cap)
  have hOut : (run (.atom .snd : Prog false Stage Colours) (Y R)).OK (history U R) 1 cap :=
    Bill.one_ok _ _
  exact (seq (f := .loop stages start (advanceStage step)) (x := x) hLoop hOut).mono (by
    simp only [Finset.sum_const,Finset.card_range,Nat.nsmul_eq_mul]
    change _ ≤ R * (C+60*(R+2)+37)+20*(s+1)+60
    have hm : R*(C+60*(R+2)+29+1) ≤ R*(C+60*(R+2)+37) :=
      Nat.mul_le_mul_left R (by omega)
    omega) le_rfl

end
end AdaptiveDFT.LinearCoverFamilyRAM


