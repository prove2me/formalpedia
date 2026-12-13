-- Prove2me | Definitions.hex_19.hex_39.Def_DSubmissionAdaptiveNativeGradeBoundaryLinkRAM
-- name    : DSubmissionAdaptiveNativeGradeBoundaryLinkRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T17:42:25.369587+00:00
-- url     : https://prove2.me/theorems/19394518-7f32-54b3-908e-bf9bcfe15e0f
-- title:
--   D module Submission.AdaptiveNative.GradeBoundaryLinkRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_49.hex_e6.Def_DSubmissionAdaptiveNativeMiddleGaugeReadoutRAM
import Definitions.hex_92.hex_a2.Def_DSubmissionAdaptiveNativePreparedGradeBoundaryRAM
import Definitions.hex_3e.hex_f9.Def_DSubmissionAdaptiveNativeAdaptiveAxisPassRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Linking the grade traversal to a physical Walsh-child boundary executor

A fixed program threads an immutable plan tape through the traversal. At each
boundary call it selects the plan by source and destination grades. Context
forwarding is charged only to the local RAM operations.
-/

namespace AdaptiveDFT.GradeBoundaryLinkRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open MiddleGradeInjectionRAM MiddleGaugeReadoutRAM
noncomputable section

def reassoc {r : Port} {c s t : Ty} : Code false r (p (p c s) t) (p c (p s t)) :=
  .fork (.comp (.atom .fst) (.atom .fst)) (.fork (.comp (.atom .fst) (.atom .snd)) (.atom .snd))

/-- Substitute an open executor for the original call. Internal recursion has
its own call scope and can be copied as-is. -/
def link {r : Port} {C A B : Ty} (exec : Code false r (p C A) B) :
    {s t : Ty} → Code false (some (A,B)) s t → Code false r (p C s) t
  | _, _, .atom instr => .comp (.atom .snd) (.atom instr)
  | _, _, .comp f g => .comp (.fork (.atom .fst) (link exec f)) (link exec g)
  | _, _, .fork f g => .fork (link exec f) (link exec g)
  | _, _, .ifz q f g => .ifz (link exec q) (link exec f) (link exec g)
  | _, _, .loop n z f => .loop (link exec n) (link exec z) (.comp reassoc (link exec f))
  | _, _, .tab n f => .tab (link exec n) (.comp reassoc (link exec f))
  | _, _, .sow n k f => .sow (link exec n) (link exec k) (.comp reassoc (link exec f))
  | _, _, .importClosed f => .comp (.atom .snd) (.importClosed f)
  | _, _, .call => exec
  | _, _, .descend base body => .comp (.atom .snd) (.descend base body)

def withoutWork (b : Bill α) : Bill α := { b with work := 0 }

/-- The linked run can add a constant per local instruction, while the work
charged by the inserted executor is carried exactly once. -/
structure Simulation (d : ℕ) (new old localBill : Bill α) : Prop where
  result : new.val=old.val
  shadow : localBill.val=old.val
  work : new.work ≤ old.work+16*localBill.work+d
  peak : new.peak ≤ old.peak
  valid : old.valid → new.valid

theorem same (b : Bill α) : Simulation 0 b b b :=
  ⟨rfl,rfl,by omega,le_rfl,id⟩

theorem atomExtra (a : Atom false s t) (x : s.T) :
    1 ≤ (a.run x).work := by
  cases a <;> try rfl
  case int o => cases o <;> rfl

theorem simpPass {a b c : Bill α} {d e : ℕ}
    {f g h : α → Bill β} (p : Simulation d a b c) (q : ∀ x, Simulation e (f x) (g x) (h x)) :
    Simulation (d+e) (a.pass f) (b.pass g) (c.pass h) := by
  obtain ⟨va,vc,wa,pa,ha⟩ := p
  obtain ⟨vy,vz,wy,py,hy⟩ := q b.val
  refine ⟨by simpa [Bill.pass,va] using vy,by simpa [Bill.pass,vc] using vz,?_,?_,?_⟩
  · simp only [Bill.pass,va,vc]; omega
  · simp only [Bill.pass,va]; exact max_le_max pa py
  · simp only [Bill.pass,va]; exact fun h => ⟨ha h.1,hy h.2⟩

theorem simpPay {a b c : Bill α} {d e i j k m : ℕ}
    (p : Simulation d a b c) (bound : d+i ≤ j+16*k+e) :
    Simulation e (a.pay i m) (b.pay j m) (c.pay k m) :=
  ⟨p.result,p.shadow,by have hw := p.work; simp only [Bill.pay]; omega,
    max_le_max p.peak le_rfl,p.valid⟩

theorem extra {a b c : Bill α} {d e i : ℕ} (p : Simulation d a b c)
    (h : d+i≤e) : Simulation e (a.pay i 0) b c :=
  ⟨p.result,p.shadow,by have hw := p.work; simp only [Bill.pay]; omega,by simpa [Bill.pay] using p.peak,p.valid⟩

theorem steps {f g h : ℕ → α → Bill α} (init : α) (n : ℕ)
    (H : ∀ i x, Simulation 10 (f i x) (g i x) (h i x)) :
    Simulation 0 (Bill.steps init f n) (Bill.steps init g n) (Bill.steps init h n) := by
  induction n with
  | zero => exact same _
  | succ n ih => exact simpPay (simpPass ih (H n)) (by decide)

theorem sow {f g h : ℕ → Bill (ℕ × α)} (n k : ℕ) (z : α)
    (H : ∀ i, Simulation 10 (f i) (g i) (h i)) :
    Simulation 0 (Bill.sow n k z f) (Bill.sow n k z g) (Bill.sow n k z h) := by
  apply simpPay (steps _ _ ?_) (by omega)
  intro i v
  exact simpPass (H i) (fun p => same (Bill.one (v.set p.1 p.2)))

theorem tab {f g h : ℕ → Bill α} (n : ℕ) (z : α)
    (H : ∀ i, Simulation 10 (f i) (g i) (h i)) :
    Simulation 0 (Bill.tab n z f) (Bill.tab n z g) (Bill.tab n z h) := by
  apply sow
  intro i
  exact simpPass (H i) (fun v => same (Bill.one (i,v)))

theorem reassoc_run {r : Port} {C s t u : Ty} (handle : Handler r) (g : Code false r (p C (p s t)) u)
    (c : C.T) (x : s.T) (y : t.T) :
    ((reassoc.comp g).run handle ((c,x),y)) = (g.run handle (c,x,y)).pay 10 0 := by
  simp [reassoc,Code.run,Bill.pass,Bill.one,Bill.pay,Atom.run]
  omega

theorem binding {r : Port} {C s t u : Ty} (h : Handler r) (f : Code false r (p C s) t)
    (g : Code false r (p C t) u) (c : C.T) (x : s.T) :
    ((Code.comp (.fork (.atom .fst) f) g).run h (c,x)) =
      ((f.run h (c,x)).pass fun y => g.run h (c,y)).pay 3 0 := by
  simp [Code.run,Bill.pass,Bill.one,Bill.pay,Atom.run]
  omega

theorem projected {r : Port} {C s t : Ty} (h : Handler r) (f : Code false r s t) (c : C.T) (x : s.T) :
    ((Code.comp (.atom .snd : Code false r (p C s) s) f).run h (c,x)) = (f.run h x).pay 2 0 := by
  simp [Code.run,Bill.pass,Bill.one,Bill.pay,Atom.run]
  omega

theorem scalarOverhead (a : Bill α) (h : 1≤a.work) : Simulation 0 (a.pay 2 0) a a :=
  ⟨rfl,rfl,by simp [Bill.pay]; omega,by simp [Bill.pay],id⟩

/-- Binder traversal simulation for concrete RAM semantics. Zeroing a boundary
bill preserves its value, so both executions take identical branches. -/
theorem link_sim {r : Port} {C A B : Ty} (exec : Code false r (p C A) B) (h : Handler r) (ctx : C.T) :
    {s t : Ty} → (f : Code false (some (A,B)) s t) → (x : s.T) →
      Simulation 0 ((link exec f).run h (ctx,x))
        (f.run (fun y => exec.run h (ctx,y)) x)
        (f.run (fun y => withoutWork (exec.run h (ctx,y))) x)
  | _, _, .atom instr, x => by
    rw [link,projected]
    exact scalarOverhead _ (atomExtra instr x)
  | _, _, .comp f g, x => by
    rw [link,binding]
    exact simpPay (simpPass (link_sim exec h ctx f x) (link_sim exec h ctx g)) (by decide)
  | _, _, .fork f g, x => by
    rw [link]
    exact simpPass (link_sim exec h ctx f x) (fun y =>
      simpPass (link_sim exec h ctx g x) (fun v => same (Bill.one (y,v))))
  | _, _, .ifz q f g, x => by
    rw [link]
    apply simpPay (simpPass (e:=0) (link_sim exec h ctx q x) ?_) (by decide)
    intro y
    by_cases hz : y=0 <;> simp only [hz,ite_true,ite_false]
    · exact link_sim exec h ctx f x
    · exact link_sim exec h ctx g x
  | _, _, .loop n z f, x => by
    rw [link]
    apply simpPay (simpPass (e:=0) (link_sim exec h ctx n x) ?_) (by decide)
    intro len
    apply simpPass (e:=0) (link_sim exec h ctx z x)
    intro init
    apply steps
    intro i y
    rw [reassoc_run]
    exact extra (link_sim exec h ctx f (x,i,y)) (by decide)
  | _, _, .tab n f, x => by
    rw [link]
    apply simpPay (simpPass (e:=0) (link_sim exec h ctx n x) ?_) (by decide)
    intro len
    apply tab
    intro i
    rw [reassoc_run]
    exact extra (link_sim exec h ctx f (x,i)) (by decide)
  | _, _, .sow n k f, x => by
    rw [link]
    apply simpPay (simpPass (e:=0) (link_sim exec h ctx n x) ?_) (by decide)
    intro len
    apply simpPass (e:=0) (link_sim exec h ctx k x)
    intro count
    apply sow
    intro i
    rw [reassoc_run]
    exact extra (link_sim exec h ctx f (x,i)) (by decide)
  | _, _, .importClosed f, x => by
    rw [link,projected]
    exact scalarOverhead _ (by change 1≤(run f x).work+1; omega)
  | _, _, .call, x => by
    rw [link]
    exact ⟨rfl,rfl,by simp [Code.run,withoutWork,Bill.pay]; omega,by simp [Code.run,Bill.pay],id⟩
  | _, _, .descend base body, x => by
    rw [link,projected]
    apply scalarOverhead
    change 1≤_+1
    omega

abbrev Plans (plan : Ty) := a (a plan)
abbrev BoundaryProgram (plan : Ty) := Code false AdaptiveAxisPassRAM.ChildPort (p plan (Bank .left)) (Bank .left)
def takeFst {r : Port} {s u v : Ty} (g : Code false r s (p u v)) := g.comp (.atom .fst)
def takeSnd {r : Port} {s u v : Ty} (g : Code false r s (p u v)) := g.comp (.atom .snd)
def read {r : Port} {s t : Ty} (x : Code false r s (a t)) (i : Code false r s w) :=
  (x.fork i).comp (.atom .look)

def selectPlan {plan : Ty} : Code false AdaptiveAxisPassRAM.ChildPort (p (Plans plan) (Boundary .left)) (p plan (Bank .left)) :=
  let grades := takeFst (.atom .snd)
  .fork (read (read (.atom .fst) (takeFst grades)) (takeSnd grades)) (takeSnd (.atom .snd))

def planAt {plan : Ty} (plans : (Plans plan).T) (src dst : ℕ) :=
  (plans.look src (Tape.empty _)).look dst plan.blank

def dispatch {plan : Ty} (exec : BoundaryProgram plan) := selectPlan.comp exec

theorem dispatch_bill {plan : Ty} (exec : BoundaryProgram plan) (h : Handler AdaptiveAxisPassRAM.ChildPort)
    (plans : (Plans plan).T) (src dst : ℕ) (X : Data) :
    ((dispatch exec).run h (plans,(src,dst),X)) = (exec.run h (planAt plans src dst,X)).pay 22 0 := by
  simp [dispatch,selectPlan,takeFst,takeSnd,read,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass,planAt,Ty.blank]
  omega

def route {plan : Ty} (exec : BoundaryProgram plan) (h : Handler AdaptiveAxisPassRAM.ChildPort)
    (plans : (Plans plan).T) : Handler (PortB .left) := fun y => (dispatch exec).run h (plans,y)

def normalized {plan : Ty} (exec : BoundaryProgram plan) :
    Code false AdaptiveAxisPassRAM.ChildPort (p (Plans plan) (Prepared .left)) (Bank .left) :=
  link (dispatch exec) (MiddleGaugeReadoutRAM.normalized .left)

def free (bh : Handler (PortB .left)) : Handler (PortB .left) := fun y => withoutWork (bh y)

open MiddleGradeTraversalRAM

theorem down_free (bh : Handler (PortB .left)) (t : ℕ) (X : Data) (i : ℕ) :
    down .left (free bh) t X i = down .left bh t X i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [down,free,withoutWork,ih]

theorem up_free (bh : Handler (PortB .left)) (t : ℕ) (X : Data) (i : ℕ) :
    up .left (free bh) t X i = up .left bh t X i := by
  induction i with
  | zero => exact down_free ..
  | succ i ih => simp [up,free,withoutWork,ih,down_free]

def overhead (t W V e : ℕ) (P : Tape ℕ) (G : Tape (ℕ×ℕ)) (U Y : Data) :=
  150*(t+1)^2+22+(∑ r ∈ Finset.range t, injectionWork t W V r)+
    250*(U.len+1)*(P.len+1)*(G.len+1)+250*(Y.len+1)*(P.len+1)*(G.len+1)+15*(e+1)+150

set_option maxHeartbeats 1500000 in
/-- Complete normalized traversal with one physical open Walsh-child port.
Every dynamic grade boundary, including its executor work, appears once. -/
theorem normalized_ok {plan : Ty} (exec : BoundaryProgram plan) (h : Handler AdaptiveAxisPassRAM.ChildPort)
    (plans : (Plans plan).T) (t e W V cap : ℕ) (P : Tape ℕ) (G : Tape (ℕ×ℕ)) (U : Data)
    (h1 : U.len+P.len+G.len+2 ≤ cap)
    (ht : t+2≤cap) (he : t+e+3≤cap)
    (hcap : ∀ r<t, t+r+W+(2*t).choose (r+1)+V+2≤cap)
    (hd : ∀ i<t, let b := downBill .left (route exec h plans) t (image 0 1 P G U) i
      b.valid ∧ b.peak≤cap)
    (hu : ∀ i<t, let b := upBill .left (route exec h plans) t (image 0 1 P G U) i
      b.valid ∧ b.peak≤cap ∧ Rectangular W ((2*t).choose (i+1)) V b.val)
    (hy : (up .left (route exec h plans) t (image 0 1 P G U) t).len+P.len+G.len+2≤cap) :
    let bh := route exec h plans
    let X := image 0 1 P G U
    let Y := up .left bh t X t
    ((normalized exec).run h (plans,((t,e),P,G),U)).OK
      (image 1 ((2:ℂ)^e/(t.factorial:ℂ)^2) P G Y)
      (17*overhead t W V e P G U Y+
        ∑ i ∈ Finset.range t, ((downBill .left bh t X i).work+(upBill .left bh t X i).work)) cap := by
  intro bh X Y
  have td := traversal_ok .left bh t W V cap X ht hcap hd hu
  have od := MiddleGaugeReadoutRAM.normalized_ok .left bh t e P G U Y _ cap h1 hy he td
  have hd' (i : ℕ) (hi : i<t) : (downBill .left (free bh) t X i).valid ∧
      (downBill .left (free bh) t X i).peak≤cap := by
    simpa [downBill,free,withoutWork,down_free] using hd i hi
  have hu' (i : ℕ) (hi : i<t) : (upBill .left (free bh) t X i).valid ∧
      (upBill .left (free bh) t X i).peak≤cap ∧
      Rectangular W ((2*t).choose (i+1)) V (upBill .left (free bh) t X i).val := by
    simpa [upBill,free,withoutWork,up_free] using hu i hi
  have tz := traversal_ok .left (free bh) t W V cap X ht hcap hd' hu'
  rw [up_free] at tz
  have oz := MiddleGaugeReadoutRAM.normalized_ok .left (free bh) t e P G U Y _ cap h1 hy he tz
  have L := link_sim (dispatch exec) h plans (MiddleGaugeReadoutRAM.normalized .left) (((t,e),P,G),U)
  refine ⟨L.result.trans od.result,le_trans L.work ?_,L.peak.trans od.bound,L.valid od.valid⟩
  have hz : ∀ i, (downBill .left (free bh) t X i).work=0 ∧ (upBill .left (free bh) t X i).work=0 := fun i => ⟨rfl,rfl⟩
  apply le_trans (Nat.add_le_add od.time (Nat.mul_le_mul_left 16 oz.time))
  simp only [fun i => (hz i).1,fun i => (hz i).2,zero_add,Finset.sum_add_distrib,overhead]
  omega

abbrev ConcretePlan := PreparedGradeBoundaryRAM.Plan
abbrev LineItem := ℕ → ℕ → Data → ℕ → ℕ
abbrev concrete := normalized PreparedGradeBoundaryRAM.execute
abbrev concreteRoute := route PreparedGradeBoundaryRAM.execute

/-- The per-rectangle RAM guarantees and address bounds for an indexed grade plan. -/
structure PlanFits (h : Handler AdaptiveAxisPassRAM.ChildPort) (plan : ConcretePlan.T) (U : Data)
    (srcRows dstRows W V cap : ℕ) (ordinary children : ℕ → ℕ) : Prop where
  rows : plan.1.1=dstRows
  width : plan.1.2=V
  labels : plan.2.2.1.len=W
  list : plan.2.2.2.len≤cap
  ranks : ∀ i<plan.2.1.len, plan.2.1.look i 0 ≤ srcRows
  ingress : plan.2.1.len+U.len+srcRows+plan.1.2+4≤cap
  output : plan.1.1+plan.1.2+plan.2.2.1.len+RectangleBankAccumulationRAM.incidenceCount plan.2.2.1+4≤cap
  rectangles : ∀ i<plan.2.2.2.len,
    let b := PreparedGradeBoundaryRAM.piece h plan.2.2.2 U i
    b.OK b.val (ordinary i+children i) cap

def localWork (plan : ConcretePlan.T) (U : Data) :=
  36*(plan.2.2.2.len+1)+96*(U.len+1)*(plan.2.1.len+1)+12*(plan.1.2+1)+
    350*(plan.1.1+1)*(plan.1.2+1)*(plan.2.2.1.len+RectangleBankAccumulationRAM.incidenceCount plan.2.2.1+1)+82

def invoice (plan : ConcretePlan.T) (U : Data) (ordinary children : ℕ → ℕ) :=
  localWork plan U+(∑ i ∈ Finset.range plan.2.2.2.len, ordinary i)+(∑ i ∈ Finset.range plan.2.2.2.len, children i)

set_option maxHeartbeats 1500000 in
theorem concrete_dispatch_ok (h : Handler AdaptiveAxisPassRAM.ChildPort) (plans : (Plans ConcretePlan).T)
    (src dst srcRows dstRows W V cap : ℕ) (U : Data) (ordinary children : ℕ → ℕ)
    (hf : PlanFits h (planAt plans src dst) U srcRows dstRows W V cap ordinary children) :
    let p := planAt plans src dst
    let b := concreteRoute h plans ((src,dst),U)
    b.OK b.val (invoice p U ordinary children) cap ∧ Rectangular W dstRows V b.val := by
  obtain ⟨rfl,rfl,rfl,hlist,hranks,hingress,houtput,hrect⟩ := hf
  intro p b
  have ok := PreparedGradeBoundaryRAM.execute_bound_ok h p.1.1 p.1.2 srcRows cap p.2.1 p.2.2.1 p.2.2.2 U ordinary children
    hlist hranks hingress houtput hrect
  have eh : b = (PreparedGradeBoundaryRAM.execute.run h (p,U)).pay 22 0 := dispatch_bill ..
  rw [eh]
  have rr := PreparedGradeBoundaryRAM.image_rectangular h p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2 U
  have hv : (PreparedGradeBoundaryRAM.execute.run h (p,U)).val = _ := ok.result
  constructor
  · rw [show ((PreparedGradeBoundaryRAM.execute.run h (p,U)).pay 22 0).val = _ from hv]
    apply (ok.pay (t:=22) (Nat.zero_le cap)).mono _ le_rfl
    dsimp [invoice,localWork]
    omega
  · exact hv.symm ▸ rr

/-- Injection keeps the shape of the freshly routed destination bank. -/
theorem add_shape (c : ℂ) (u v : Data) (W R V : ℕ) (hu : Rectangular W R V u) :
    Rectangular W R V (addBank c u v) := by
  refine ⟨hu.1,fun l hl => ?_⟩
  change ((Tape.tab u.len _).look l (Tape.empty _)).len=R ∧ _
  rw [Tape.look_tab,if_pos (hu.1 ▸ hl)]
  refine ⟨(hu.2 l hl).1,fun r hr => ?_⟩
  change (((Tape.tab u.len _).look l (Tape.empty _)).look r (Tape.empty _)).len=V
  rw [Tape.look_tab,if_pos (hu.1 ▸ hl)]
  change ((Tape.tab (u.look l (Tape.empty _)).len _).look r (Tape.empty _)).len=V
  rw [Tape.look_tab,if_pos ((hu.2 l hl).1 ▸ hr)]
  exact (hu.2 l hl).2 r hr

/-- Run the fixed prepared rectangle executor throughout the normalized
traversal. The plan condition refers only to individual rectangle bills
and their directory and shape contracts, on adjacent physical grades. -/
theorem concrete_ok (h : Handler AdaptiveAxisPassRAM.ChildPort) (plans : (Plans ConcretePlan).T)
    (t e W V cap : ℕ) (P : Tape ℕ) (G : Tape (ℕ×ℕ)) (U : Data) (ordinary children : LineItem)
    (hU : U.len=W) (hP : P.len=(2*t).choose t) (hG : G.len=V)
    (hsize : W+P.len+V+2≤cap) (ht : t+2≤cap) (he : t+e+3≤cap)
    (hcap : ∀ r<t, t+r+W+(2*t).choose (r+1)+V+2≤cap)
    (hplan : ∀ src dst, src≤t → dst≤t → (src+1=dst ∨ dst+1=src) →
      ∀ u : Data, Rectangular W ((2*t).choose src) V u →
        PlanFits h (planAt plans src dst) u ((2*t).choose src) ((2*t).choose dst) W V cap (ordinary src dst u) (children src dst u)) :
    let bh := concreteRoute h plans
    let X := image 0 1 P G U
    let Y := up .left bh t X t
    let charges (s d : ℕ) (z : Data) := invoice (planAt plans s d) z (ordinary s d z) (children s d z)
    (concrete.run h (plans,((t,e),P,G),U)).OK (image 1 ((2:ℂ)^e/(t.factorial:ℂ)^2) P G Y)
      (17*overhead t W V e P G U Y+∑ i ∈ Finset.range t,
        (charges (t-i) (t-i-1) (down .left bh t X i)+charges i (i+1) (up .left bh t X i))) cap := by
  intro bh X Y charges
  have xt : Rectangular W ((2*t).choose t) V X := by
    refine ⟨hU,fun i hi => ?_⟩
    have hi' : i<U.len := hU ▸ hi
    constructor
    · simp [X,image,Tape.look_tab,hi',hP]
    · intro j hj
      have hj' : j<P.len := hP ▸ hj
      simp [X,image,Tape.look_tab,hi',hj',hG]
  let rows (s : ℕ) := (2*t).choose s
  have edge (s d : ℕ) (hs : s≤t) (hd : d≤t) (adj : s+1=d ∨ d+1=s) (z : Data) (shape : Rectangular W (rows s) V z) :
      let b := bh ((s,d),z)
      b.OK b.val (charges s d z) cap ∧ Rectangular W (rows d) V b.val :=
    concrete_dispatch_ok h plans s d (rows s) (rows d) W V cap z _ _ (hplan s d hs hd adj z shape)
  have low (i : ℕ) (hi : i≤t) : Rectangular W (rows (t-i)) V (down .left bh t X i) := by
    induction i with
    | zero => simpa [down] using xt
    | succ i ih =>
      exact (edge (t-i) (t-i-1) (by omega) (by omega) (Or.inr (by omega)) _ (ih (by omega))).2
  have high (i : ℕ) (hi : i≤t) : Rectangular W (rows i) V (up .left bh t X i) := by
    induction i with
    | zero => simpa [up] using low t (le_refl _)
    | succ i ih =>
      exact add_shape _ _ _ _ _ _ (edge i (i+1) (by omega) hi (Or.inl rfl) _ (ih (by omega))).2
  have downOk (i : ℕ) (hi : i<t) := edge (t-i) (t-i-1) (by omega) (by omega) (Or.inr (by omega)) _ (low i (by omega))
  have upOk (i : ℕ) (hi : i<t) := edge i (i+1) (by omega) (by omega) (Or.inl rfl) _ (high i (by omega))
  have hb := normalized_ok PreparedGradeBoundaryRAM.execute h plans t e W V cap P G U (by rwa [hU,hG]) ht he hcap
    (fun i hi => ⟨(downOk i hi).1.valid,(downOk i hi).1.bound⟩)
    (fun i hi => ⟨(upOk i hi).1.valid,(upOk i hi).1.bound,(upOk i hi).2⟩)
    (by rw [(high t le_rfl).1,hG]; exact hsize)
  apply hb.mono (Nat.add_le_add_left (Finset.sum_le_sum ?_) _) le_rfl
  intro i hi
  exact Nat.add_le_add (downOk i (Finset.mem_range.mp hi)).1.time (upOk i (Finset.mem_range.mp hi)).1.time

end
end AdaptiveDFT.GradeBoundaryLinkRAM


