-- Prove2me | Definitions.hex_ab.hex_96.Def_DSubmissionAdaptiveNativeRectangleBankAccumulationRAM
-- name    : DSubmissionAdaptiveNativeRectangleBankAccumulationRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T17:18:22.252581+00:00
-- url     : https://prove2.me/theorems/ab963476-b6ca-50a6-ba14-7baa6db4d6e6
-- title:
--   D module Submission.AdaptiveNative.RectangleBankAccumulationRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_b7.hex_66.Def_DSubmissionAdaptiveNativeMiddleGradeInjectionRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Accumulating rectangle-local grade banks

The supplied directory lists the rectangle and local destination label
for each incidence. Each rectangle has already completed its readout,
including normalization. The identity contribution initializes the sum.
No step scans the full bank of labels or the full rectangle list at a
single scalar output.
-/

namespace AdaptiveDFT.RectangleBankAccumulationRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open MiddleGradeInjectionRAM (Bank Data)
noncomputable section

abbrev Reference := p w w
abbrev Directory := a (a Reference)
abbrev Input (cl : Paint) := p (p w w) (p Directory (p (a (Bank cl)) (Bank cl)))
abbrev Label (cl : Paint) := p (Input cl) w
abbrev Row (cl : Paint) := p (Label cl) w
abbrev Cell (cl : Paint) := p (Row cl) w
abbrev Step (cl : Paint) := p (Cell cl) (p w (c cl))

def fst {s u v : Ty} (x : Prog false s (p u v)) := Code.comp x (.atom .fst)
def snd {s u v : Ty} (x : Prog false s (p u v)) := Code.comp x (.atom .snd)
def len {s u : Ty} (x : Prog false s (a u)) := Code.comp x (.atom .len)
def get {s u : Ty} (x : Prog false s (a u)) (i : Prog false s w) :=
  Code.comp (.fork x i) (.atom .look)

def directory {cl : Paint} : Prog false (Input cl) Directory := fst (.atom .snd)
def incidences {cl : Paint} : Prog false (Label cl) (a Reference) :=
  get (.comp (.atom .fst) directory) (.atom .snd)
def args {cl : Paint} : Prog false (Cell cl) (Input cl) := fst (fst (.atom .fst))
def dereference {cl : Paint} : Prog false (Step cl) Reference :=
  get (.comp (fst (fst (.atom .fst))) incidences) (fst (.atom .snd))
def rectangle {cl : Paint} : Prog false (Step cl) (Bank cl) :=
  get (fst (snd (snd (.comp (.atom .fst) args)))) (fst dereference)
def contribution {cl : Paint} : Prog false (Step cl) (c cl) :=
  get (get (get rectangle (snd dereference)) (snd (fst (.atom .fst)))) (snd (.atom .fst))
def update {cl : Paint} : Prog false (Step cl) (c cl) :=
  .comp (.fork (snd (.atom .snd)) contribution) (.atom (.add cl))
def initial {cl : Paint} : Prog false (Cell cl) (c cl) :=
  get (get (get (snd (snd (snd args))) (snd (fst (.atom .fst)))) (snd (.atom .fst))) (.atom .snd)
def accumulateCell {cl : Paint} : Prog false (Cell cl) (c cl) :=
  .loop (len (.comp (fst (.atom .fst)) incidences)) initial update
def accumulateRow {cl : Paint} : Prog false (Row cl) (a (c cl)) :=
  .tab (snd (fst (fst (.atom .fst)))) accumulateCell
def accumulateLabel {cl : Paint} : Prog false (Label cl) (a (a (c cl))) :=
  .tab (fst (fst (.atom .fst))) accumulateRow

/-- Read only occupied destination incidences, preserving label, grade
and physical coordinate order in the fresh output bank. -/
def accumulate (cl : Paint) : Prog false (Input cl) (Bank cl) :=
  .tab (len directory) accumulateLabel

abbrev Lists := Tape (Tape (ℕ × ℕ))
abbrev Pieces := Tape Data
def entries (D : Lists) (label : ℕ) := D.look label (Tape.empty _)
def incidenceCount (D : Lists) := ∑ label ∈ range D.len, (entries D label).len
def cell (U : Data) (label row x : ℕ) : ℂ :=
  ((U.look label (Tape.empty _)).look row (Tape.empty _)).look x 0

def sumTo (X : Pieces) (U : Data) (E : Tape (ℕ × ℕ)) (label row x n : ℕ) : ℂ :=
  cell U label row x + ∑ j ∈ range n,
    let e := E.look j (0,0)
    cell (X.look e.1 (Tape.empty _)) e.2 row x

def output (B V : ℕ) (D : Lists) (X : Pieces) (U : Data) : Data :=
  Tape.tab D.len fun label => Tape.tab B fun row => Tape.tab V fun x =>
    sumTo X U (entries D label) label row x (entries D label).len

theorem tab_ok {s u : Ty} (n : Prog false s w) (f : Prog false (p s w) u)
    (a : s.T) (k cost cap : ℕ) (W : ℕ → ℕ) (z : ℕ → u.T)
    (hn : (run n a).OK k cost cap) (hk : k ≤ cap)
    (hf : ∀ i < k, (run f (a,i)).OK (z i) (W i) cap) :
    (run (.tab n f) a).OK (Tape.tab k z) (cost + (1 + ∑ i ∈ range k, (W i+3) + (1+k)) + 1) cap :=
  (hn.pass (f := fun l => Bill.tab l u.blank (fun i => run f (a,i)))
    (Bill.tab_ok W k cap u.blank hk hf)).pay (Nat.zero_le cap)

set_option maxRecDepth 1024 in
/-- The scalar loop charges exactly the occupied degree of each label.
The bound also includes every output allocation. -/
theorem accumulate_ok (cl : Paint) (B V : ℕ) (D : Lists) (X : Pieces) (U : Data) :
    (run (accumulate cl) ((B,V),D,X,U)).OK (output B V D X U)
      (350*(B+1)*(V+1)*(D.len+incidenceCount D+1))
      (B+V+D.len+incidenceCount D+4) := by
  let cap := B+V+D.len+incidenceCount D+4
  let input : (Input cl).T := ((B,V),D,X,U)
  have hlabel (l : ℕ) (hl : l < D.len) : (run accumulateLabel (input,l)).OK
      (Tape.tab B fun r => Tape.tab V fun x => sumTo X U (entries D l) l r x (entries D l).len)
      (300*(B+1)*(V+1)*((entries D l).len+1)) cap := by
    let E := entries D l
    have he : E.len ≤ incidenceCount D :=
      single_le_sum (fun (i : ℕ) _ => Nat.zero_le (entries D i).len) (mem_range.mpr hl)
    have hrow (r : ℕ) (_ : r < B) : (run accumulateRow ((input,l),r)).OK
        (Tape.tab V fun x => sumTo X U E l r x E.len) (260*(V+1)*(E.len+1)) cap := by
      have hcell (x : ℕ) (_ : x < V) : (run accumulateCell (((input,l),r),x)).OK
          (sumTo X U E l r x E.len) (240*(E.len+1)) cap := by
        let state : (Cell cl).T := (((input,l),r),x)
        let body (j : ℕ) (y : ℂ) := run update (state,j,y)
        have hstep (j : ℕ) (_ : j < E.len) :
            (body j (sumTo X U E l r x j)).OK (sumTo X U E l r x (j+1)) 180 cap := by
          refine ⟨?_, ?_, ?_, ?_⟩ <;>
            simp [body, state, update, contribution, rectangle, dereference, args, incidences,
              directory, get, fst, snd, run, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay,
              Ty.blank, sumTo, sum_range_succ, input, E, entries, cell, add_assoc]
        have hloop := Bill.native_steps_ok (v := sumTo X U E l r x) (f := body) (fun _ => 180)
          E.len cap (by omega) hstep
        have hlen : (run (len (.comp (fst (.atom .fst)) incidences) :
            Prog false (Cell cl) w) state).OK E.len 30 cap := by
          refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [len, incidences, directory, get, fst, state,
            run, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay, Bill.word, cap]
          exact he.trans (by omega)
        have hinit : (run initial state).OK (sumTo X U E l r x 0) 40 cap := by
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [initial, args, get, fst, snd, state, input, sumTo,
            cell, run, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay, Ty.blank]
        have hm := (hlen.pass (f := fun n => (run initial state).pass
          fun y => Bill.steps y body n) (hinit.pass hloop)).pay (t := 1) (Nat.zero_le cap)
        exact hm.mono (by simp; omega) le_rfl
      have hlen : (run (snd (fst (fst (.atom .fst))) : Prog false (Row cl) w)
          ((input,l),r)).OK V 7 cap := by
        refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [fst, snd, run, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
      exact (tab_ok _ _ _ V 7 cap _ _ hlen (by omega) hcell).mono (by simp; nlinarith) le_rfl
    have hlen : (run (fst (fst (.atom .fst)) : Prog false (Label cl) w) (input,l)).OK B 5 cap := by
      refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [fst, run, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
    apply (tab_ok _ _ _ B 5 cap _ _ hlen (by omega) hrow).mono _ le_rfl
    simp only [sum_const, card_range, nsmul_eq_mul]
    dsimp [E]
    generalize (entries D l).len = e
    ring_nf
    omega
  have hlen : (run (len directory) input).OK D.len 7 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [len, directory, fst, run, Code.run, Atom.run, input,
      Bill.one, Bill.pass, Bill.pay, Bill.word, cap]
    omega
  apply (tab_ok _ _ _ D.len 7 cap _ _ hlen (by omega) hlabel).mono _ le_rfl
  have hsum : (∑ i ∈ range D.len, (300*(B+1)*(V+1)*((entries D i).len+1)+3)) =
      300*(B+1)*(V+1)*(incidenceCount D+D.len)+3*D.len := by
    simp [sum_add_distrib, ← mul_sum, incidenceCount, Nat.mul_comm 3]
  rw [hsum]
  generalize incidenceCount D = c
  generalize D.len = d
  ring_nf
  omega

end
end AdaptiveDFT.RectangleBankAccumulationRAM


