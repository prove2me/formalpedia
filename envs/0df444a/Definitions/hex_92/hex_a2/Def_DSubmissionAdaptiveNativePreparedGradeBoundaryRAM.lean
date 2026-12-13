-- Prove2me | Definitions.hex_92.hex_a2.Def_DSubmissionAdaptiveNativePreparedGradeBoundaryRAM
-- name    : DSubmissionAdaptiveNativePreparedGradeBoundaryRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T17:39:27.697021+00:00
-- url     : https://prove2.me/theorems/92a24d93-71da-5fd8-8ada-0b7f98851ede
-- title:
--   D module Submission.AdaptiveNative.PreparedGradeBoundaryRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_1b.hex_4a.Def_DSubmissionAdaptiveNativeChargedRectangleBoundaryRAM
import Definitions.hex_2b.hex_4a.Def_DSubmissionAdaptiveNativeFreeRectangleBoundaryRAM
import Definitions.hex_46.hex_d4.Def_DSubmissionAdaptiveNativeMiddleIdentityBoundaryRAM
import Definitions.hex_ab.hex_96.Def_DSubmissionAdaptiveNativeRectangleBankAccumulationRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Execute a whole prepared physical grade boundary

Each plan slot holds a charged or free rectangle. Evaluate it once on
the shared source bank and keep its local destination bank. The final
tabulation follows the supplied per-label incidence directory. The
identity ranks are read from the same preparation as the real queries.
-/

namespace AdaptiveDFT.PreparedGradeBoundaryRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveAxisPassRAM (ChildPort)
open MiddleGradeInjectionRAM (Bank Data Rectangular)
noncomputable section

abbrev Rect := p w (p ChargedRectangleBoundaryRAM.Plan FreeRectangleBoundaryRAM.Plan)
abbrev Plan := p (p w w) (p (a w) (p RectangleBankAccumulationRAM.Directory (a Rect)))
abbrev Input := p Plan (Bank .left)
abbrev Part := p Rect (Bank .left)
abbrev Row := a (c .left)
abbrev Program := Code false ChildPort

def fst {s u v : Ty} (x : Program s (p u v)) := Code.comp x (.atom .fst)
def snd {s u v : Ty} (x : Program s (p u v)) := Code.comp x (.atom .snd)
def len {s u : Ty} (x : Program s (a u)) := Code.comp x (.atom .len)
def get {s u : Ty} (x : Program s (a u)) (i : Program s w) :=
  Code.comp (.fork x i) (.atom .look)

def rectangle : Program Part (Bank .left) :=
  .ifz (fst (.atom .fst))
    (.comp (.fork (fst (snd (.atom .fst))) (.atom .snd)) ChargedRectangleBoundaryRAM.execute)
    (.comp (.fork (snd (snd (.atom .fst))) (.atom .snd)) FreeRectangleBoundaryRAM.execute)

def plans : Program Input (a Rect) := snd (snd (snd (.atom .fst)))
def args : Program (p Input w) Part :=
  .fork (get (.comp (.atom .fst) plans) (.atom .snd)) (snd (.atom .fst))

def pieces : Program Input (a (Bank .left)) :=
  .tab (len plans) (.comp args rectangle)

def zero : Program Input Row := .tab (snd (fst (.atom .fst))) (.atom (.cz .left))
def identityBank : Program Input (Bank .left) :=
  .comp (.fork (.fork (fst (snd (.atom .fst))) zero) (.atom .snd))
    (.importClosed (MiddleIdentityBoundaryRAM.gatherBank .left))
def parts : Program Input (RectangleBankAccumulationRAM.Input .left) :=
  .fork (fst (.atom .fst)) (.fork (fst (snd (snd (.atom .fst)))) (.fork pieces identityBank))

def execute : Program Input (Bank .left) :=
  .comp parts (.importClosed (RectangleBankAccumulationRAM.accumulate .left))

def piece (h : Handler ChildPort) (P : Tape Rect.T) (U : Data) (i : ℕ) : Bill Data :=
  rectangle.run h (P.look i Rect.blank,U)
def pieceImage (h : Handler ChildPort) (P : Tape Rect.T) (U : Data) :=
  Tape.tab P.len fun i => (piece h P U i).val

def identityImage (V : ℕ) (R : Tape ℕ) (U : Data) := MiddleIdentityBoundaryRAM.image R V U
def image (h : Handler ChildPort) (B V : ℕ) (R : Tape ℕ) (D : RectangleBankAccumulationRAM.Lists)
    (P : Tape Rect.T) (U : Data) :=
  RectangleBankAccumulationRAM.output B V D (pieceImage h P U) (identityImage V R U)

theorem seq {s t u : Ty} {h : Handler ChildPort} {f : Program s t} {g : Program t u}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (f.run h x).OK y k cap)
    (hg : (g.run h y).OK z l cap) : ((f.comp g).run h x).OK z (k+l+1) cap :=
  (hf.pass hg).pay (Nat.zero_le cap)
theorem pair {s t u : Ty} {h : Handler ChildPort} {f : Program s t} {g : Program s u}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (f.run h x).OK y k cap)
    (hg : (g.run h x).OK z l cap) : ((f.fork g).run h x).OK (y,z) (k+(l+1)) cap :=
  hf.pass (hg.pass (Bill.one_ok _ cap))

theorem charged_branch_ok (h : Handler ChildPort) (C : ChargedRectangleBoundaryRAM.Plan.T)
    (F : FreeRectangleBoundaryRAM.Plan.T) (U Y : Data) (work cap : ℕ)
    (hg : (ChargedRectangleBoundaryRAM.execute.run h (C,U)).OK Y work cap) :
    (rectangle.run h ((0,C,F),U)).OK Y (work+18) cap := by
  have hp : ((.fork (fst (snd (.atom .fst))) (.atom .snd) :
       Program Part ChargedRectangleBoundaryRAM.Input).run h ((0,C,F),U)).OK (C,U) 7 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [fst, snd, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
  have hq : ((fst (.atom .fst) : Program Part w).run h ((0,C,F),U)).OK 0 3 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [fst, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
  let branch (tag : ℕ) := if tag = 0 then
    ((.comp (.fork (fst (snd (.atom .fst))) (.atom .snd)) ChargedRectangleBoundaryRAM.execute :
      Program Part (Bank .left)).run h ((0,C,F),U)) else
    ((.comp (.fork (snd (snd (.atom .fst))) (.atom .snd)) FreeRectangleBoundaryRAM.execute :
      Program Part (Bank .left)).run h ((0,C,F),U))
  have hb : (branch 0).OK Y (7+work+1) cap := seq hp hg
  exact ((hq.pass (f := branch) hb).pay (t := 1) (Nat.zero_le cap)).mono (by omega) le_rfl

theorem free_branch_ok (h : Handler ChildPort) (tag : ℕ) (ht : tag ≠ 0)
    (C : ChargedRectangleBoundaryRAM.Plan.T) (F : FreeRectangleBoundaryRAM.Plan.T)
    (U Y : Data) (work cap : ℕ)
    (hg : (FreeRectangleBoundaryRAM.execute.run h (F,U)).OK Y work cap) :
    (rectangle.run h ((tag,C,F),U)).OK Y (work+18) cap := by
  have hp : ((.fork (snd (snd (.atom .fst))) (.atom .snd) :
       Program Part FreeRectangleBoundaryRAM.Input).run h ((tag,C,F),U)).OK (F,U) 7 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [snd, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
  have hq : ((fst (.atom .fst) : Program Part w).run h ((tag,C,F),U)).OK tag 3 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [fst, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
  let branch (u : ℕ) := if u = 0 then
    ((.comp (.fork (fst (snd (.atom .fst))) (.atom .snd)) ChargedRectangleBoundaryRAM.execute :
      Program Part (Bank .left)).run h ((tag,C,F),U)) else
    ((.comp (.fork (snd (snd (.atom .fst))) (.atom .snd)) FreeRectangleBoundaryRAM.execute :
      Program Part (Bank .left)).run h ((tag,C,F),U))
  have hb : (branch tag).OK Y (7+work+1) cap := by
    simpa only [branch, if_neg ht] using seq hp hg
  exact ((hq.pass (f := branch) hb).pay (t := 1) (Nat.zero_le cap)).mono (by omega) le_rfl

theorem pieces_ok (h : Handler ChildPort) (B V cap : ℕ) (R : Tape ℕ)
    (D : RectangleBankAccumulationRAM.Lists) (P : Tape Rect.T) (U : Data) (hP : P.len ≤ cap)
    (hfit : ∀ i < P.len, (piece h P U i).valid ∧ (piece h P U i).peak ≤ cap) :
    (pieces.run h (((B,V),R,D,P),U)).OK (pieceImage h P U)
      (36*(P.len+1) + ∑ i ∈ range P.len, (piece h P U i).work) cap := by
  let x : Input.T := (((B,V),R,D,P),U)
  have hr (i : ℕ) (hi : i < P.len) : ((args.comp rectangle).run h (x,i)).OK
      (piece h P U i).val (24+(piece h P U i).work) cap := by
    have ha : (args.run h (x,i)).OK (P.look i Rect.blank,U) 23 cap := by
      refine ⟨rfl, ?_, ?_, ?_⟩ <;>
        simp [args, plans, snd, get, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
    have hb : (piece h P U i).OK (piece h P U i).val (piece h P U i).work cap :=
      ⟨rfl,le_rfl,(hfit i hi).2,(hfit i hi).1⟩
    exact (seq ha (g := rectangle) hb).mono (by omega) le_rfl
  have hL : ((len plans).run h x).OK P.len 10 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp [len, plans, snd, x, Code.run, Atom.run, Bill.one, Bill.word, Bill.pass, Bill.pay, hP]
  let loop (k : ℕ) := Bill.tab k (Tape.empty _) fun i => (args.comp rectangle).run h (x,i)
  have ht := Bill.tab_ok (fun i => 24+(piece h P U i).work) P.len cap (Tape.empty _) hP hr
  apply ((hL.pass (f := loop) ht).pay (t := 1) (Nat.zero_le cap)).mono _ le_rfl
  simp only [add_assoc, sum_add_distrib, sum_const, card_range, Nat.nsmul_eq_mul]
  omega

theorem identity_ok (h : Handler ChildPort) (B V n cap : ℕ) (R : Tape ℕ)
    (D : RectangleBankAccumulationRAM.Lists) (P : Tape Rect.T) (U : Data)
    (hcap : R.len+U.len+n+V+4 ≤ cap) (hR : ∀ i < R.len, R.look i 0 ≤ n) :
    (identityBank.run h (((B,V),R,D,P),U)).OK (identityImage V R U)
      (96*(U.len+1)*(R.len+1)+12*(V+1)+24) cap := by
  let x : Input.T := (((B,V),R,D,P),U)
  let z := MiddleIdentityBoundaryRAM.zeroRow V
  let length : Program Input w := snd (fst (.atom .fst))
  let blank : Program (p Input w) (c .left) := .atom (.cz .left)
  have hV : (length.run h x).OK V 5 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp [length, fst, snd, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
  have ht := Bill.tab_ok (fun _ => 1) V cap (0:ℂ) (by omega)
    (fun i _ => (show (blank.run h (x,i)).OK (0:ℂ) 1 cap from Bill.one_ok _ _))
  have hz : (zero.run h x).OK z (12*(V+1)) cap :=
    ((hV.pass (f := fun k => Bill.tab k (0:ℂ) (fun i => blank.run h (x,i))) ht).pay
      (t := 1) (Nat.zero_le cap)).mono (by simp; omega) le_rfl
  have hr : ((fst (snd (.atom .fst)) : Program Input (a w)).run h x).OK R 5 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [fst, snd, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
  have hu : ((.atom .snd : Program Input (Bank .left)).run h x).OK U 1 cap := Bill.one_ok _ _
  have hg := MiddleIdentityBoundaryRAM.gatherBank_ok .left R V U n cap hR (by omega)
  have hh := seq (pair (pair hr hz) hu) (g := .importClosed (MiddleIdentityBoundaryRAM.gatherBank .left))
    (hg.pay (t := 1) (Nat.zero_le cap))
  exact hh.mono (by omega) le_rfl

/-- Evaluate all three boundary contributions. The rectangle work is the
sum of actual executions on this boundary's live input bank. -/
theorem execute_ok (h : Handler ChildPort) (B V n cap : ℕ) (R : Tape ℕ)
    (D : RectangleBankAccumulationRAM.Lists) (P : Tape Rect.T) (U : Data)
    (hP : P.len ≤ cap) (hR : ∀ i < R.len, R.look i 0 ≤ n)
    (hId : R.len+U.len+n+V+4 ≤ cap)
    (hDest : B+V+D.len+RectangleBankAccumulationRAM.incidenceCount D+4 ≤ cap)
    (hfit : ∀ i < P.len, (piece h P U i).valid ∧ (piece h P U i).peak ≤ cap) :
    (execute.run h (((B,V),R,D,P),U)).OK (image h B V R D P U)
      (36*(P.len+1) + 96*(U.len+1)*(R.len+1) + 12*(V+1) +
        350*(B+1)*(V+1)*(D.len+RectangleBankAccumulationRAM.incidenceCount D+1) + 60 +
        ∑ i ∈ range P.len, (piece h P U i).work) cap := by
  let x : Input.T := (((B,V),R,D,P),U)
  have hc : ((fst (.atom .fst) : Program Input (p w w)).run h x).OK (B,V) 3 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [fst, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
  have hd : ((fst (snd (snd (.atom .fst))) : Program Input RectangleBankAccumulationRAM.Directory).run h x).OK
      D 7 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [fst, snd, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
  have hp := pieces_ok h B V cap R D P U hP hfit
  have hi := identity_ok h B V n cap R D P U hId hR
  have hw := (RectangleBankAccumulationRAM.accumulate_ok .left B V D
    (pieceImage h P U) (identityImage V R U)).mono le_rfl hDest
  have hdone := seq (pair hc (pair hd (pair hp hi)))
    (g := .importClosed (RectangleBankAccumulationRAM.accumulate .left))
    (hw.pay (t := 1) (Nat.zero_le cap))
  exact hdone.mono (by omega) le_rfl

theorem image_rectangular (h : Handler ChildPort) (B V : ℕ) (R : Tape ℕ)
    (D : RectangleBankAccumulationRAM.Lists) (P : Tape Rect.T) (U : Data) :
    Rectangular D.len B V (image h B V R D P U) := by
  refine ⟨rfl, fun l hl => ?_⟩
  simp only [image, RectangleBankAccumulationRAM.output, Tape.look_tab, if_pos hl, Tape.len_tab, true_and]
  intro r hr
  rw [if_pos hr]
  rfl

/-- Plug the charged and free rectangle invoices into the executed boundary.
No child bill is multiplied by the number of labels or query boundaries. -/
theorem execute_bound_ok (h : Handler ChildPort) (B V n cap : ℕ) (R : Tape ℕ)
    (D : RectangleBankAccumulationRAM.Lists) (P : Tape Rect.T) (U : Data)
    (ordinary childWork : ℕ → ℕ) (hP : P.len ≤ cap) (hR : ∀ i < R.len, R.look i 0 ≤ n)
    (hId : R.len+U.len+n+V+4 ≤ cap)
    (hDest : B+V+D.len+RectangleBankAccumulationRAM.incidenceCount D+4 ≤ cap)
    (hfit : ∀ i < P.len, (piece h P U i).OK (piece h P U i).val (ordinary i+childWork i) cap) :
    (execute.run h (((B,V),R,D,P),U)).OK (image h B V R D P U)
      (36*(P.len+1) + 96*(U.len+1)*(R.len+1) + 12*(V+1) +
        350*(B+1)*(V+1)*(D.len+RectangleBankAccumulationRAM.incidenceCount D+1) + 60 +
        (∑ i ∈ range P.len, ordinary i) + (∑ i ∈ range P.len, childWork i)) cap := by
  have hh := execute_ok h B V n cap R D P U hP hR hId hDest (fun i hi =>
    ⟨(hfit i hi).valid,(hfit i hi).bound⟩)
  have hk := sum_le_sum (fun i hi => (hfit i (mem_range.mp hi)).time)
  rw [sum_add_distrib] at hk
  exact hh.mono (by omega) le_rfl

end
end AdaptiveDFT.PreparedGradeBoundaryRAM


