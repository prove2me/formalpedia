-- Prove2me | Definitions.hex_b7.hex_66.Def_DSubmissionAdaptiveNativeMiddleGradeInjectionRAM
-- name    : DSubmissionAdaptiveNativeMiddleGradeInjectionRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T16:59:37.015245+00:00
-- url     : https://prove2.me/theorems/b7660dd2-610a-5ca9-9a39-423dd37e84de
-- title:
--   D module Submission.AdaptiveNative.MiddleGradeInjectionRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Mathlib.Data.Nat.Factorial.Basic

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # The upward boundary and saved-grade injection in the middle traversal

Banks retain the three nested physical indices (label, grade row, coordinate).
One open boundary call computes the next ascending bank. The fixed code then
generates the new scalar from its predecessor and injects the retained raw
descent bank at that grade.
-/

namespace AdaptiveDFT.MiddleGradeInjectionRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
noncomputable section

abbrev Bank (cl : Paint) := a (a (a (c cl)))
abbrev Data := Tape (Tape (Tape ℂ))
abbrev Pair (t : Ty) := p sc (p t t)

def fst {r : Port} {s a b : Ty} (f : Code false r s (p a b)) := Code.comp f (.atom .fst)
def snd {r : Port} {s a b : Ty} (f : Code false r s (p a b)) := Code.comp f (.atom .snd)
def op {r : Port} {s : Ty} (f : NOp) (a b : Code false r s w) := Code.comp (.fork a b) (.atom (.int f))
def get {t s : Ty} (a : Prog false s (Ty.a t)) (i : Prog false s w) := Code.comp (.fork a i) (.atom .look)

theorem comp_ok {r : Port} {s t u : Ty} (h : Handler r) {f : Code false r s t} {g : Code false r t u}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (f.run h x).OK y k cap)
    (hg : (g.run h y).OK z l cap) : ((f.comp g).run h x).OK z (k+l+1) cap :=
  (hf.pass hg).pay (Nat.zero_le cap)

theorem fork_ok {r : Port} {s t u : Ty} (h : Handler r) {f : Code false r s t} {g : Code false r s u}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (f.run h x).OK y k cap)
    (hg : (g.run h x).OK z l cap) : ((f.fork g).run h x).OK (y,z) (k+(l+1)) cap :=
  hf.pass (hg.pass (Bill.one_ok _ _))

/-- Generate a natural as a prepared field scalar through charged unit additions. -/
def integer : Prog false w sc := .loop (.atom .id) (.atom (.cz .scalar))
  (.comp (.fork (snd (.atom .snd)) (.atom .cone)) (.atom (.add .scalar)))

theorem integer_ok (n cap : ℕ) (hn : n ≤ cap) : (run integer n).OK (n:ℂ) (12*(n+1)) cap := by
  let step : Prog false (p w (p w sc)) sc :=
    .comp (.fork (snd (.atom .snd)) (.atom .cone)) (.atom (.add .scalar))
  have hstep (j : ℕ) (_ : j<n) : (run step (n,j,(j:ℂ))).OK ((j+1:ℕ):ℂ) 9 cap := by
    refine ⟨by simp [step,snd,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass],?_,?_,?_⟩ <;>
      norm_num [step,snd,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
  have hiter := Bill.native_steps_ok (v:=fun j : ℕ => (j:ℂ)) (f:=fun j z => run step (n,j,z))
    (fun _ => 9) n cap hn hstep
  simp only [Nat.cast_zero] at hiter
  have hzero := (Bill.one_ok (0:ℂ) cap).pass (f:=fun z => Bill.steps z (fun j z => run step (n,j,z)) n) hiter
  have hloop := ((Bill.one_ok n cap).pass (f:=fun k => (Bill.one (0:ℂ)).pass
    (fun z => Bill.steps z (fun j z => run step (n,j,z)) k)) hzero).pay (t:=1) (Nat.zero_le cap)
  exact hloop.mono (by simp; omega) le_rfl

/-- The scalar attached to the saved raw descent at grade r. -/
def coefficient (t r : ℕ) : ℂ := (-1:ℂ)^r*(t.descFactorial r:ℂ)^2

@[simp] theorem coefficient_zero (t : ℕ) : coefficient t 0 = 1 := by simp [coefficient]

theorem coefficient_succ (t r : ℕ) :
    coefficient t (r+1) = -(coefficient t r)*((t-r:ℕ):ℂ)^2 := by
  simp only [coefficient,Nat.descFactorial_succ,Nat.cast_mul,pow_succ]
  ring

/-- At the top the signed coefficient is the square factorial used for
the final normalization of the physical traversal. -/
theorem coefficient_top (t : ℕ) : coefficient t t = (-1:ℂ)^t*(t.factorial:ℂ)^2 := by
  rw [coefficient,Nat.descFactorial_self]

def update : Prog false (p w sc) sc :=
  let square : Prog false (p sc sc) sc := .comp (.fork (.atom .fst) (.atom .fst)) (.atom (.scale .scalar))
  let neg : Prog false (p sc sc) sc := .comp (.fork (.atom (.cz .scalar)) (.atom .snd)) (.atom (.sub .scalar))
  .comp (.fork (.comp (.atom .fst) integer) (.atom .snd)) (.comp (.fork neg square) (.atom (.scale .scalar)))

theorem update_ok (t r cap : ℕ) (hn : t-r ≤ cap) :
    (run update (t-r,coefficient t r)).OK (coefficient t (r+1)) (14*(t-r+1)+30) cap := by
  let n := t-r
  let c := coefficient t r
  let arg : (p w sc).T := (n,c)
  have hi := comp_ok (r:=none) () (f:=(.atom .fst : Prog false (p w sc) w)) (x:=arg) (Bill.one_ok n cap) (integer_ok n cap hn)
  have hq := fork_ok (r:=none) () hi (f:=.comp (.atom .fst) integer) (g:=(.atom .snd : Prog false (p w sc) sc)) (Bill.one_ok c cap)
  let arithmetic : Prog false (p sc sc) sc := .comp (.fork
    (.comp (.fork (.atom (.cz .scalar)) (.atom .snd)) (.atom (.sub .scalar)))
    (.comp (.fork (.atom .fst) (.atom .fst)) (.atom (.scale .scalar)))) (.atom (.scale .scalar))
  have hc : (run arithmetic ((n:ℂ),c)).OK (coefficient t (r+1)) 18 cap := by
    refine ⟨?_,?_,?_,?_⟩ <;> simp [arithmetic,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass,coefficient_succ,pow_two,c,n]
  exact (comp_ok (r:=none) () hq hc).mono (by dsimp [n]; omega) le_rfl

def scalarCell (cl : Paint) : Prog false (Pair (c cl)) (c cl) :=
  .comp (.fork (fst (.atom .snd)) (.comp (.fork (.atom .fst) (snd (.atom .snd))) (.atom (.scale cl))))
    (.atom (.add cl))

def lane {t : Ty} (cell : Prog false (Pair t) t) : Prog false (Pair (a t)) (a t) :=
  let args : Prog false (p (Pair (a t)) w) (Pair t) := .fork (fst (.atom .fst))
    (.fork (get (fst (snd (.atom .fst))) (.atom .snd)) (get (snd (snd (.atom .fst))) (.atom .snd)))
  .tab (.comp (fst (.atom .snd)) (.atom .len)) (.comp args cell)

def zip {α : Type} (zero : α) (f : α → α → α) (x y : Tape α) :=
  Tape.tab x.len fun i => f (x.look i zero) (y.look i zero)

def addBank (c : ℂ) (u d : Data) : Data :=
  zip (Tape.empty _) (zip (Tape.empty _) (zip 0 (fun x y => x+c*y))) u d

/-- A single physical addition for each label, grade row, and occupied coordinate. -/
def inject (cl : Paint) := lane (lane (lane (scalarCell cl)))

theorem lane_ok {t : Ty} (cell : Prog false (Pair t) t) (c : ℂ) (X Y : Tape t.T)
    (F : t.T → t.T → t.T) (w cap : ℕ) (hcap : X.len ≤ cap)
    (hc : ∀ i < X.len, (run cell (c,X.look i t.blank,Y.look i t.blank)).OK
      (F (X.look i t.blank) (Y.look i t.blank)) w cap) :
    (run (lane cell) (c,X,Y)).OK (zip t.blank F X Y) ((w+40)*(X.len+1)) cap := by
  let args : Prog false (p (Pair (a t)) Ty.w) (Pair t) := .fork (fst (.atom .fst))
    (.fork (get (fst (snd (.atom .fst))) (.atom .snd)) (get (snd (snd (.atom .fst))) (.atom .snd)))
  have ha (i : ℕ) : (run args ((c,X,Y),i)).OK (c,X.look i t.blank,Y.look i t.blank) 28 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> norm_num [args,fst,snd,get,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
  have hb := Bill.tab_ok (f:=fun i => run (args.comp cell) ((c,X,Y),i)) (v:=fun i => F (X.look i t.blank) (Y.look i t.blank)) (fun _ => 28+w+1) X.len cap t.blank hcap
    (fun i hi => comp_ok (r:=none) () (ha i) (hc i hi))
  have hl : (run (.comp (fst (.atom .snd)) (.atom .len) : Prog false (Pair (a t)) Ty.w)
      (c,X,Y)).OK X.len 5 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass,Bill.word,hcap]
  exact ((hl.pass hb).pay (t:=1) (Nat.zero_le cap)).mono (by simp; nlinarith) le_rfl

def Rectangular (W R V : ℕ) (u : Data) : Prop :=
  u.len = W ∧ ∀ i < W, (u.look i (Tape.empty _)).len = R ∧ ∀ j < R,
    ((u.look i (Tape.empty _)).look j (Tape.empty _)).len = V

theorem inject_ok (cl : Paint) (c : ℂ) (u d : Data) (W R V cap : ℕ)
    (shape : Rectangular W R V u) (hc : W+R+V ≤ cap) :
    (run (inject cl) (c,u,d)).OK (addBank c u d) (150*(W+1)*(R+1)*(V+1)) cap := by
  unfold inject addBank
  apply ((lane_ok (lane (lane (scalarCell cl))) c u d _ (100*(R+1)*(V+1)) cap (by rw [shape.1]; omega) ?_)).mono _ le_rfl
  · intro i hi
    let U := u.look i (Tape.empty _)
    let D := d.look i (Tape.empty _)
    have hr := shape.2 i (shape.1 ▸ hi)
    change (run (lane (lane (scalarCell cl))) (c,U,D)).OK _ _ _
    apply ((lane_ok (lane (scalarCell cl)) c U D _ (56*(V+1)) cap (by change (u.look i (Tape.empty _)).len ≤ cap; omega) ?_)).mono _ le_rfl
    · intro j hj
      have hv := hr.2 j (hr.1 ▸ hj)
      let x := U.look j (Tape.empty _)
      let y := D.look j (Tape.empty _)
      change (run (lane (scalarCell cl)) (c,x,y)).OK _ _ _
      have cell (a b : ℂ) : (run (scalarCell cl) (c,a,b)).OK (a+c*b) 16 cap := by
        refine ⟨rfl,?_,?_,?_⟩ <;> norm_num [scalarCell,fst,snd,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
      exact (lane_ok (scalarCell cl) c x y _ 16 cap (by dsimp [x,U]; rw [hv]; omega)
        (fun _ _ => cell _ _)).mono (by dsimp [x,U]; rw [hv]) le_rfl
    · dsimp [U]; rw [hr.1]; ring_nf; omega
  · rw [shape.1]; ring_nf; omega

/-- Every occupied physical slot receives its own saved descending value. -/
theorem addBank_at (c : ℂ) (U D : Data) (W R V : ℕ) (hu : Rectangular W R V U)
    (i j x : ℕ) (hi : i < W) (hj : j < R) (hx : x < V) :
    (((addBank c U D).look i (Tape.empty _)).look j (Tape.empty _)).look x 0 =
      (((U.look i (Tape.empty _)).look j (Tape.empty _)).look x 0) +
      c*(((D.look i (Tape.empty _)).look j (Tape.empty _)).look x 0) := by
  have hi' : i < U.len := hu.1.symm ▸ hi
  have hj' : j < (U.look i (Tape.empty _)).len := (hu.2 i hi).1.symm ▸ hj
  have hx' : x < ((U.look i (Tape.empty _)).look j (Tape.empty _)).len := ((hu.2 i hi).2 j hj).symm ▸ hx
  simp only [addBank,zip,Tape.look_tab,if_pos hi',if_pos hj',if_pos hx']

abbrev Boundary (cl : Paint) := p (p w w) (Bank cl)
abbrev PortB (cl : Paint) : Port := some (Boundary cl,Bank cl)
abbrev Input (cl : Paint) := p (p w w) (p sc (p (Bank cl) (Bank cl)))

def rank {cl : Paint} : Code false (PortB cl) (Input cl) w := snd (.atom .fst)
def gap {cl : Paint} : Code false (PortB cl) (Input cl) w :=
  op .sub (fst (.atom .fst)) rank
def coefficientArgs {cl : Paint} : Code false (PortB cl) (Input cl) (p w sc) :=
  .fork gap (fst (.atom .snd))
def boundaryArgs {cl : Paint} : Code false (PortB cl) (Input cl) (Boundary cl) :=
  .fork (.fork rank (op .add rank (.atom (.lit 1)))) (fst (snd (.atom .snd)))
def saved {cl : Paint} : Code false (PortB cl) (Input cl) (Bank cl) :=
  snd (snd (.atom .snd))

/-- One genuine call to the grade-boundary router, followed by the updated
coefficient and scalar injection. The input banks are current ascent and saved descent. -/
def advance (cl : Paint) : Code false (PortB cl) (Input cl) (p sc (Bank cl)) :=
  .comp (.fork (.comp coefficientArgs (.importClosed update))
    (.fork (.comp boundaryArgs .call) saved)) (.fork (.atom .fst) (.importClosed (inject cl)))

theorem advance_ok (cl : Paint) (route : Handler (PortB cl)) (t r W R V cap : ℕ)
    (up down : Data) (hc : t+r+W+R+V+2 ≤ cap)
    (valid : (route ((r,r+1),up)).valid) (peak : (route ((r,r+1),up)).peak ≤ cap)
    (shape : Rectangular W R V (route ((r,r+1),up)).val) :
    ((advance cl).run route ((t,r),coefficient t r,up,down)).OK
      (coefficient t (r+1),addBank (coefficient t (r+1)) (route ((r,r+1),up)).val down)
      ((route ((r,r+1),up)).work + 150*(W+1)*(R+1)*(V+1) + 14*(t-r+1)+120) cap := by
  let x : (Input cl).T := ((t,r),coefficient t r,up,down)
  let y := route ((r,r+1),up)
  let c := coefficient t (r+1)
  have hca : (coefficientArgs.run route x).OK (t-r,coefficient t r) 22 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [coefficientArgs,gap,rank,fst,snd,op,x,Code.run,Atom.run,NOp.run,
      Bill.one,Bill.word,Bill.pay,Bill.pass]
    omega
  have hu := (update_ok t r cap (by omega)).pay (t:=1) (Nat.zero_le cap)
  have hnew := comp_ok route hca (g:=.importClosed update) hu
  have hba : (boundaryArgs.run route x).OK ((r,r+1),up) 26 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [boundaryArgs,rank,fst,snd,op,x,Code.run,Atom.run,NOp.run,
      Bill.one,Bill.word,Bill.pay,Bill.pass]
    omega
  have hy : y.OK y.val y.work cap := ⟨rfl,le_rfl,peak,valid⟩
  have hcall := comp_ok route hba (g:=.call) (hy.pay (t:=1) (Nat.zero_le cap))
  have hsave : (saved.run route x).OK down 5 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [saved,snd,x,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
  have hp := fork_ok route hnew (fork_ok route hcall hsave)
  have hinj := (inject_ok cl c y.val down W R V cap shape (by omega)).pay (t:=1) (Nat.zero_le cap)
  have finish := fork_ok route (f:=(.atom .fst : Code false (PortB cl) (Pair (Bank cl)) sc))
    (g:=.importClosed (inject cl)) (x:=(c,y.val,down)) (Bill.one_ok c cap) hinj
  exact (comp_ok route hp finish).mono (by dsimp [y]; omega) le_rfl


end
end AdaptiveDFT.MiddleGradeInjectionRAM


