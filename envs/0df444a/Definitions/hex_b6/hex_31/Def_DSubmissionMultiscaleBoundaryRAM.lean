-- Prove2me | Definitions.hex_b6.hex_31.Def_DSubmissionMultiscaleBoundaryRAM
-- name    : DSubmissionMultiscaleBoundaryRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T06:44:45.169242+00:00
-- url     : https://prove2.me/theorems/b6310a25-2daa-503e-998c-1c40cb1169a9
-- title:
--   D module Submission.Multiscale.BoundaryRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_a7.hex_16.Def_DSubmissionMultiscaleTreeBundleRAM
import Definitions.hex_92.hex_a2.Def_DSubmissionAdaptiveNativePreparedGradeBoundaryRAM
import Definitions.hex_29.hex_fb.Def_DSubmissionAdaptiveNativeFreeRectangleEndpointsRAM

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! # The multiscale grade boundary executor

One program for every adjacent grade boundary. Its plan has six parts:
1. the root chirp: a signed diagonal on every source label, written as an
   endpoint phase with no bundle axes, so it makes no recursive calls;
2. the ingress levels: `TreeBundleRAM.step` applied level by level from the
   chirped bank, giving the ingress leaf bank;
3. the free rectangles: `PreparedGradeBoundaryRAM.execute` on the leaf bank,
   whose directory accumulates the rectangle outputs into the egress leaf bank;
4. the egress levels: per level a `TreeBundleRAM.step` with identity parents,
   then an accumulation of the children into their parents;
5. the final chirp on the destination labels, the same kind of phase as 1;
6. the charged part: `PreparedGradeBoundaryRAM.execute` on the original bank,
   which holds the charged pieces and the identity (padding query) ranks.
The result is the injected sum of the free and charged destination banks. -/

namespace Multiscale.BoundaryRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveDFT
open AdaptiveDFT.AdaptiveAxisPassRAM (ChildPort)
open AdaptiveDFT.MiddleGradeInjectionRAM (Bank Data Rectangular)
noncomputable section

abbrev Phase := p (p FreeRectangleEndpointsRAM.Config w) (a FreeRectangleEndpointsRAM.Descriptor)
abbrev Level := p (p w w) (a TreeBundleRAM.Descriptor)
/-- Header `(R, V)` (rows and coordinates) and the parent directory. -/
abbrev Fold := p (p w w) RectangleBankAccumulationRAM.Directory
abbrev Ingress := p Phase (a Level)
abbrev Egress := p (a (p Level Fold)) Phase
abbrev Free := p Ingress (p PreparedGradeBoundaryRAM.Plan Egress)
abbrev Plan := p Free PreparedGradeBoundaryRAM.Plan
abbrev Input := p Plan (Bank .left)
abbrev Program (s t : Ty) := Code false ChildPort s t

def fst {s x y : Ty} (g : Program s (p x y)) := g.comp (.atom .fst)
def snd {s x y : Ty} (g : Program s (p x y)) := g.comp (.atom .snd)
def len {s t : Ty} (g : Program s (a t)) := g.comp (.atom .len)
def get {s t : Ty} (g : Program s (a t)) (i : Program s w) := (g.fork i).comp (.atom .look)

/-- Apply a phase (in place, `dst = true`) to a bank. -/
def phaseOn {s : Ty} (ph : Program s Phase) (x : Program s (Bank .left)) : Program s (Bank .left) :=
  (Code.fork (fst ph) (Code.fork (snd ph) x)).comp (FreeRectangleEndpointsRAM.phase true)

/-- One tree level on a bank. -/
def levelOn {s : Ty} (lv : Program s Level) (x : Program s (Bank .left)) : Program s (Bank .left) :=
  (Code.fork (fst lv) (Code.fork (snd lv) x)).comp TreeBundleRAM.step

/-- The empty bank. -/
def emptyBank {s : Ty} : Program s (Bank .left) :=
  Code.tab (.atom (.lit 0)) (Code.tab (.atom (.lit 0)) (Code.tab (.atom (.lit 0)) (.atom (.cz .left))))

/-- Accumulate the nodes of one bank into the parents of a fold. -/
def foldOn {s : Ty} (fd : Program s Fold) (x : Program s (Bank .left)) : Program s (Bank .left) :=
  (Code.fork (fst fd) (Code.fork (snd fd)
    (Code.fork (Code.tab (.atom (.lit 1)) (Code.comp (.atom .fst) x)) emptyBank))).comp
    (.importClosed (RectangleBankAccumulationRAM.accumulate .left))

/-- The plan parts. -/
def freePlan : Program Input Free := fst (.atom .fst)
def ingress : Program Input Ingress := fst freePlan
def rectangles : Program Input PreparedGradeBoundaryRAM.Plan := fst (snd freePlan)
def egress : Program Input Egress := snd (snd freePlan)
def charged : Program Input PreparedGradeBoundaryRAM.Plan := snd (.atom .fst)

/-- Root chirp, then the ingress levels. -/
def ingressBank : Program Input (Bank .left) :=
  .loop (len (snd ingress)) (phaseOn (fst ingress) (.atom .snd))
    (levelOn (get (snd (.comp (.atom .fst) ingress)) (fst (.atom .snd))) (snd (.atom .snd)))

/-- The rectangles on the ingress leaves, accumulated into the egress leaves. -/
def leafBank : Program Input (Bank .left) :=
  (Code.fork rectangles ingressBank).comp PreparedGradeBoundaryRAM.execute

/-- The egress levels, then the final chirp. The loop body sees
`(input, (i, bank))` and applies the `i`-th egress level. -/
def egressBank : Program Input (Bank .left) :=
  let level : Program (p Input (p w (Bank .left))) (p Level Fold) :=
    get (fst (.comp (.atom .fst) egress)) (fst (.atom .snd))
  phaseOn (snd egress)
    (.loop (len (fst egress)) leafBank (foldOn (snd level) (levelOn (fst level) (snd (.atom .snd)))))

/-- The charged destination bank. -/
def chargedBank : Program Input (Bank .left) :=
  (Code.fork charged (.atom .snd)).comp PreparedGradeBoundaryRAM.execute

/-- The multiscale boundary: free plus charged. -/
def execute : Program Input (Bank .left) :=
  (Code.fork (.atom .cone) (Code.fork egressBank chargedBank)).comp
    (.importClosed (MiddleGradeInjectionRAM.inject .left))

end
end Multiscale.BoundaryRAM

namespace Multiscale.BoundaryRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveDFT
open AdaptiveDFT.AdaptiveAxisPassRAM (ChildPort)
open AdaptiveDFT.MiddleGradeInjectionRAM (Bank Data Rectangular)
noncomputable section

/-! ## Stage-wise semantics -/

theorem seq {s t u : Ty} {h : Handler ChildPort} {f : Program s t} {g : Program t u}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (f.run h x).OK y k cap)
    (hg : (g.run h y).OK z l cap) : ((f.comp g).run h x).OK z (k+l+1) cap :=
  (hf.pass hg).pay (Nat.zero_le cap)
theorem pair {s t u : Ty} {h : Handler ChildPort} {f : Program s t} {g : Program s u}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (f.run h x).OK y k cap)
    (hg : (g.run h x).OK z l cap) : ((f.fork g).run h x).OK (y,z) (k+(l+1)) cap :=
  hf.pass (hg.pass (Bill.one_ok _ cap))
theorem fst_ok {s x y : Ty} {h : Handler ChildPort} {g : Program s (p x y)}
    {i : s.T} {v : (p x y).T} {k cap : ℕ} (hg : (g.run h i).OK v k cap) :
    ((fst g).run h i).OK v.1 (k+2) cap :=
  seq (g := .atom .fst) hg (Bill.one_ok _ _)
theorem snd_ok {s x y : Ty} {h : Handler ChildPort} {g : Program s (p x y)}
    {i : s.T} {v : (p x y).T} {k cap : ℕ} (hg : (g.run h i).OK v k cap) :
    ((snd g).run h i).OK v.2 (k+2) cap :=
  seq (g := .atom .snd) hg (Bill.one_ok _ _)
theorem loop_ok {s t : Ty} {h : Handler ChildPort} {n : Program s w} {init : Program s t}
    {body : Program (p s (p w t)) t} {x : s.T} {v : ℕ → t.T} {N kn ki cap : ℕ} (W : ℕ → ℕ)
    (hn : (n.run h x).OK N kn cap) (hi : (init.run h x).OK (v 0) ki cap) (hN : N ≤ cap)
    (hb : ∀ i < N, (body.run h (x,(i,v i))).OK (v (i+1)) (W i) cap) :
    ((Code.loop n init body).run h x).OK (v N)
      (kn + (ki + (1 + ∑ i ∈ range N, (W i + 1))) + 1) cap :=
  (hn.pass (f := fun l => (init.run h x).pass (fun y =>
      Bill.steps y (fun i z => body.run h (x,(i,z))) l))
    (hi.pass (f := fun y => Bill.steps y (fun i z => body.run h (x,(i,z))) N)
      (Bill.native_steps_ok W N cap hN hb))).pay (Nat.zero_le cap)

def phaseIn (ph : Phase.T) (X : Data) : FreeRectangleEndpointsRAM.Input.T := (ph.1, ph.2, X)
def levelIn (lv : Level.T) (X : Data) : TreeBundleRAM.Input.T := (lv.1, lv.2, X)
def emptyVal : Data := Tape.tab 0 fun _ => Tape.tab 0 fun _ => Tape.tab 0 fun _ => (0 : ℂ)
def foldIn (fd : Fold.T) (X : Data) : (RectangleBankAccumulationRAM.Input .left).T :=
  (fd.1, fd.2, Tape.tab 1 (fun _ => X), emptyVal)

variable (h : Handler ChildPort)

def phaseBill (ph : Phase.T) (X : Data) := (FreeRectangleEndpointsRAM.phase true).run h (phaseIn ph X)
def levelBill (lv : Level.T) (X : Data) := TreeBundleRAM.step.run h (levelIn lv X)
def foldBill (fd : Fold.T) (X : Data) := run (RectangleBankAccumulationRAM.accumulate .left) (foldIn fd X)
def preparedBill (P : PreparedGradeBoundaryRAM.Plan.T) (X : Data) := PreparedGradeBoundaryRAM.execute.run h (P, X)

/-- The ingress banks: the chirped input, then one bank per level. -/
def ingressAt (plan : Plan.T) (U : Data) : ℕ → Data
  | 0 => (phaseBill h plan.1.1.1 U).val
  | i+1 => (levelBill h (plan.1.1.2.look i Level.blank) (ingressAt plan U i)).val

def leaves (plan : Plan.T) (U : Data) : Data := ingressAt h plan U plan.1.1.2.len

def egressLevel (plan : Plan.T) (i : ℕ) : (p Level Fold).T := plan.1.2.2.1.look i (p Level Fold).blank

/-- The egress banks: the accumulated rectangle outputs, then one bank per level. -/
def egressAt (plan : Plan.T) (U : Data) : ℕ → Data
  | 0 => (preparedBill h plan.1.2.1 (leaves h plan U)).val
  | i+1 => (foldBill (egressLevel plan i).2
      (levelBill h (egressLevel plan i).1 (egressAt plan U i)).val).val

def freeOut (plan : Plan.T) (U : Data) : Data :=
  (phaseBill h plan.1.2.2.2 (egressAt h plan U plan.1.2.2.1.len)).val

theorem phaseOn_ok {s : Ty} {ph : Program s Phase} {x : Program s (Bank .left)} {i : s.T}
    {P : Phase.T} {X Y : Data} {kp kx wb cap : ℕ} (hp : (ph.run h i).OK P kp cap)
    (hx : (x.run h i).OK X kx cap) (hb : (phaseBill h P X).OK Y wb cap) :
    ((phaseOn ph x).run h i).OK Y (2*kp+kx+wb+7) cap :=
  (seq (pair (fst_ok hp) (pair (snd_ok hp) hx)) hb).mono (by omega) le_rfl

theorem levelOn_ok {s : Ty} {lv : Program s Level} {x : Program s (Bank .left)} {i : s.T}
    {L : Level.T} {X Y : Data} {kp kx wb cap : ℕ} (hp : (lv.run h i).OK L kp cap)
    (hx : (x.run h i).OK X kx cap) (hb : (levelBill h L X).OK Y wb cap) :
    ((levelOn lv x).run h i).OK Y (2*kp+kx+wb+7) cap :=
  (seq (pair (fst_ok hp) (pair (snd_ok hp) hx)) hb).mono (by omega) le_rfl

theorem emptyBank_ok {s : Ty} (i : s.T) (cap : ℕ) :
    ((emptyBank : Program s (Bank .left)).run h i).OK emptyVal 4 cap := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [emptyBank, Code.run, Atom.run, Bill.tab, Bill.sow, Bill.steps, Bill.one,
      Bill.word, Bill.pass, Bill.pay]
    unfold emptyVal Tape.tab
    congr 1
    funext j
    exact j.elim0
  all_goals simp [emptyBank, Code.run, Atom.run, Bill.tab, Bill.sow, Bill.steps, Bill.one,
    Bill.word, Bill.pass, Bill.pay]

theorem foldOn_ok {s : Ty} {fd : Program s Fold} {x : Program s (Bank .left)} {i : s.T}
    {F : Fold.T} {X Y : Data} {kp kx wb cap : ℕ} (hp : (fd.run h i).OK F kp cap)
    (hx : (x.run h i).OK X kx cap) (hb : (foldBill F X).OK Y wb cap) (hc : 1 ≤ cap) :
    ((foldOn fd x).run h i).OK Y (2*kp+kx+wb+23) cap := by
  have hbody : ((Code.comp (.atom .fst) x : Program (p s w) (Bank .left)).run h (i,0)).OK
      X (1+kx+1) cap := seq (Bill.one_ok _ _) hx
  have ht := Bill.tab_ok (fun _ => 1+kx+1) 1 cap (Bank .left).blank hc
    (v := fun _ => X) (f := fun j => (Code.comp (.atom .fst) x : Program (p s w) (Bank .left)).run h (i,j))
    (fun j hj => by obtain rfl : j = 0 := by omega
                    exact hbody)
  have hT : ((Code.tab (.atom (.lit 1)) (Code.comp (.atom .fst) x) :
      Program s (a (Bank .left))).run h i).OK (Tape.tab 1 fun _ => X) (kx+10) cap :=
    (((Bill.word_ok hc).pass (f := fun l => Bill.tab l (Bank .left).blank
      (fun j => (Code.comp (.atom .fst) x : Program (p s w) (Bank .left)).run h (i,j))) ht).pay
      (t := 1) (Nat.zero_le cap)).mono (by simp; omega) le_rfl
  have hw := seq (pair (fst_ok hp) (pair (snd_ok hp) (pair hT (emptyBank_ok h i cap))))
    (g := .importClosed (RectangleBankAccumulationRAM.accumulate .left))
    (hb.pay (t := 1) (Nat.zero_le cap))
  exact hw.mono (by omega) le_rfl

def chargedOut (plan : Plan.T) (U : Data) : Data := (preparedBill h plan.2 U).val

def image (plan : Plan.T) (U : Data) : Data :=
  MiddleGradeInjectionRAM.addBank 1 (freeOut h plan U) (chargedOut h plan U)

/-- Composition: if every stage is OK, the executor is OK with the sum of the
stage bills plus a wiring overhead. -/
theorem execute_ok (plan : Plan.T) (U : Data) (cap W R V : ℕ)
    (wRoot wLevel wRect wEgress wFold wFinal wCharged : ℕ → ℕ)
    (hn : plan.1.1.2.len ≤ cap) (hm : plan.1.2.2.1.len ≤ cap)
    (hRoot : (phaseBill h plan.1.1.1 U).OK (ingressAt h plan U 0) (wRoot 0) cap)
    (hLevel : ∀ i < plan.1.1.2.len,
      (levelBill h (plan.1.1.2.look i Level.blank) (ingressAt h plan U i)).OK
        (ingressAt h plan U (i+1)) (wLevel i) cap)
    (hRect : (preparedBill h plan.1.2.1 (leaves h plan U)).OK (egressAt h plan U 0) (wRect 0) cap)
    (hEgress : ∀ i < plan.1.2.2.1.len,
      (levelBill h (egressLevel plan i).1 (egressAt h plan U i)).valid ∧
      (levelBill h (egressLevel plan i).1 (egressAt h plan U i)).peak ≤ cap ∧
      (levelBill h (egressLevel plan i).1 (egressAt h plan U i)).work ≤ wEgress i)
    (hFold : ∀ i < plan.1.2.2.1.len,
      (foldBill (egressLevel plan i).2 (levelBill h (egressLevel plan i).1 (egressAt h plan U i)).val).OK
        (egressAt h plan U (i+1)) (wFold i) cap)
    (hFinal : (phaseBill h plan.1.2.2.2 (egressAt h plan U plan.1.2.2.1.len)).OK
        (freeOut h plan U) (wFinal 0) cap)
    (hCharged : (preparedBill h plan.2 U).OK (chargedOut h plan U) (wCharged 0) cap)
    (shape : Rectangular W R V (freeOut h plan U)) (hcap : W + R + V ≤ cap) :
    (execute.run h (plan, U)).OK (image h plan U)
      (wRoot 0 + wRect 0 + wFinal 0 + wCharged 0 +
        ∑ i ∈ range plan.1.1.2.len, (wLevel i + 41) +
        ∑ i ∈ range plan.1.2.2.1.len, (wEgress i + wFold i + 110) +
        150*(W+1)*(R+1)*(V+1) + 200) cap := by
  let x : Input.T := (plan, U)
  have hIng : ((ingress : Program Input Ingress).run h x).OK plan.1.1 5 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp [ingress, freePlan, fst, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
  have hRec : ((rectangles : Program Input _).run h x).OK plan.1.2.1 7 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp [rectangles, freePlan, fst, snd, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
  have hEg : ((egress : Program Input Egress).run h x).OK plan.1.2.2 7 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp [egress, freePlan, fst, snd, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
  have hCh : ((charged : Program Input _).run h x).OK plan.2 3 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp [charged, snd, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
  -- ingress
  have hn' : ((len (snd ingress) : Program Input w).run h x).OK plan.1.1.2.len 9 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp [len, ingress, freePlan, fst, snd, x, Code.run, Atom.run, Bill.one, Bill.word,
        Bill.pass, Bill.pay, hn]
  have hU : ((.atom .snd : Program Input (Bank .left)).run h x).OK U 1 cap := Bill.one_ok U cap
  have hinit := phaseOn_ok h (fst_ok hIng) hU hRoot
  have hI : ((ingressBank).run h x).OK (leaves h plan U)
      (9 + (2*(5+2)+1+wRoot 0+7 + (1 + ∑ i ∈ range plan.1.1.2.len, (wLevel i + 40 + 1))) + 1)
      cap := by
    unfold ingressBank leaves
    refine loop_ok (s := Input) (t := Bank .left) (x := x) (v := ingressAt h plan U)
      (fun i => wLevel i + 40) hn' hinit hn ?_
    intro i hi
    have hlv : ((get (snd (.comp (.atom .fst) ingress)) (fst (.atom .snd)) :
        Program (p Input (p w (Bank .left))) Level).run h (x,(i,ingressAt h plan U i))).OK
        (plan.1.1.2.look i Level.blank) 15 cap := by
      refine ⟨rfl, ?_, ?_, ?_⟩ <;>
        simp [get, ingress, freePlan, fst, snd, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
    have hz : ((snd (.atom .snd) : Program (p Input (p w (Bank .left))) (Bank .left)).run h
        (x,(i,ingressAt h plan U i))).OK (ingressAt h plan U i) 3 cap := by
      refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [snd, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
    exact (levelOn_ok h hlv hz (hLevel i hi)).mono (by omega) le_rfl
  -- leaves
  have hL : ((leafBank).run h x).OK (egressAt h plan U 0) _ cap := seq (pair hRec hI) hRect
  -- egress
  have hm' : ((len (fst egress) : Program Input w).run h x).OK plan.1.2.2.1.len 11 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp [len, egress, freePlan, fst, snd, x, Code.run, Atom.run, Bill.one, Bill.word,
        Bill.pass, Bill.pay, hm]
  have hloop := loop_ok (s := Input) (t := Bank .left) (x := x) (v := egressAt h plan U)
    (n := len (fst egress)) (init := leafBank)
    (body := foldOn (snd (get (fst (.comp (.atom .fst) egress)) (fst (.atom .snd))))
        (levelOn (fst (get (fst (.comp (.atom .fst) egress)) (fst (.atom .snd)))) (snd (.atom .snd))))
    (fun i => wEgress i + wFold i + 109) hm' hL hm (by
    intro i hi
    have hc : 1 ≤ cap := by omega
    have hlv : ((get (fst (.comp (.atom .fst) egress)) (fst (.atom .snd)) :
        Program (p Input (p w (Bank .left))) (p Level Fold)).run h (x,(i,egressAt h plan U i))).OK
        (egressLevel plan i) 17 cap := by
      refine ⟨rfl, ?_, ?_, ?_⟩ <;>
        simp [get, egress, freePlan, fst, snd, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
    have hz : ((snd (.atom .snd) : Program (p Input (p w (Bank .left))) (Bank .left)).run h
        (x,(i,egressAt h plan U i))).OK (egressAt h plan U i) 3 cap := by
      refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [snd, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
    obtain ⟨e1, e2, e3⟩ := hEgress i hi
    have hlb : (levelBill h (egressLevel plan i).1 (egressAt h plan U i)).OK
        (levelBill h (egressLevel plan i).1 (egressAt h plan U i)).val (wEgress i) cap :=
      ⟨rfl, e3, e2, e1⟩
    have hlev := levelOn_ok h (fst_ok hlv) hz hlb
    exact (foldOn_ok h (snd_ok hlv) hlev (hFold i hi) hc).mono (by omega) le_rfl)
  have hE : ((egressBank).run h x).OK (freeOut h plan U) _ cap :=
    phaseOn_ok h (snd_ok hEg) hloop hFinal
  have hC : ((chargedBank).run h x).OK (chargedOut h plan U) _ cap :=
    seq (pair hCh hU) hCharged
  have hinj := (MiddleGradeInjectionRAM.inject_ok .left 1 (freeOut h plan U) (chargedOut h plan U)
    W R V cap shape hcap).pay (t := 1) (Nat.zero_le cap)
  have hone : ((.atom .cone : Program Input sc).run h x).OK 1 1 cap := Bill.one_ok _ cap
  have hall := seq (pair hone (pair hE hC))
    (g := .importClosed (MiddleGradeInjectionRAM.inject .left)) hinj
  unfold execute image
  refine hall.mono ?_ le_rfl
  have e1 : ∑ i ∈ range plan.1.1.2.len, (wLevel i + 40 + 1) =
      ∑ i ∈ range plan.1.1.2.len, (wLevel i + 41) := rfl
  have e2 : ∑ i ∈ range plan.1.2.2.1.len, (wEgress i + wFold i + 109 + 1) =
      ∑ i ∈ range plan.1.2.2.1.len, (wEgress i + wFold i + 110) := rfl
  rw [e1, e2]
  generalize ∑ i ∈ range plan.1.1.2.len, (wLevel i + 41) = A
  generalize ∑ i ∈ range plan.1.2.2.1.len, (wEgress i + wFold i + 110) = B
  generalize 150 * (W + 1) * (R + 1) * (V + 1) = C
  omega

end
end Multiscale.BoundaryRAM


