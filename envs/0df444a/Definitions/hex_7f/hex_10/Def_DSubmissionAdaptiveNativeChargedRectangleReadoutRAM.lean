-- Prove2me | Definitions.hex_7f.hex_10.Def_DSubmissionAdaptiveNativeChargedRectangleReadoutRAM
-- name    : DSubmissionAdaptiveNativeChargedRectangleReadoutRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T17:11:41.413033+00:00
-- url     : https://prove2.me/theorems/7f10a158-caff-52df-99fc-8b1a1eafbba3
-- title:
--   D module Submission.AdaptiveNative.ChargedRectangleReadoutRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_b7.hex_66.Def_DSubmissionAdaptiveNativeMiddleGradeInjectionRAM
import Definitions.hex_29.hex_fb.Def_DSubmissionAdaptiveNativeFreeRectangleEndpointsRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Readout of a charged rectangle's common query banks

For a local destination label, grade row, and physical output address,
read one signed transpose-map entry per query. Scale the query sum once.
The common bundled banks are inputs to this closed program. -/

namespace AdaptiveDFT.ChargedRectangleReadoutRAM

open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open MiddleGradeInjectionRAM (Bank Data Rectangular)
noncomputable section

abbrev Entry := p w w
abbrev Maps := a (a (a Entry))
abbrev Input (cl : Paint) := p (p w (p w w)) (p sc (p Maps (Bank cl)))
abbrev Label (cl : Paint) := p (Input cl) w
abbrev Row (cl : Paint) := p (Label cl) w
abbrev Cell (cl : Paint) := p (Row cl) w
abbrev Step (cl : Paint) := p (Cell cl) (p w (c cl))

def fst {s u v : Ty} (x : Prog false s (p u v)) := Code.comp x (.atom .fst)
def snd {s u v : Ty} (x : Prog false s (p u v)) := Code.comp x (.atom .snd)
def len {s u : Ty} (x : Prog false s (a u)) := Code.comp x (.atom .len)
def get {s u : Ty} (x : Prog false s (a u)) (i : Prog false s w) :=
  Code.comp (.fork x i) (.atom .look)

def config {cl : Paint} : Prog false (Cell cl) (Input cl) := fst (fst (.atom .fst))
def maps {cl : Paint} : Prog false (Input cl) Maps := fst (snd (.atom .snd))
def common {cl : Paint} : Prog false (Input cl) (Bank cl) := snd (snd (.atom .snd))
def qindex {cl : Paint} : Prog false (Step cl) w := fst (.atom .snd)
def lindex {cl : Paint} : Prog false (Step cl) w := snd (fst (fst (.atom .fst)))
def rindex {cl : Paint} : Prog false (Step cl) w := snd (fst (.atom .fst))
def atEntry {cl : Paint} : Prog false (Step cl) Entry :=
  get (get (get (.comp (.comp (.atom .fst) config) maps) qindex) lindex) (snd (.atom .fst))
def value {cl : Paint} : Prog false (Step cl) (c cl) :=
  get (get (get (.comp (.comp (.atom .fst) config) common) qindex) rindex) (fst atEntry)
def signed {cl : Paint} : Prog false (Step cl) (c cl) :=
  .ifz (snd atEntry) value (.comp (.fork (.atom (.cz cl)) value) (.atom (.sub cl)))
def addTerm {cl : Paint} : Prog false (Step cl) (c cl) :=
  .comp (.fork (snd (.atom .snd)) signed) (.atom (.add cl))
def count {cl : Paint} : Prog false (Cell cl) w := len (.comp config common)
def sumCell {cl : Paint} : Prog false (Cell cl) (c cl) := .loop count (.atom (.cz cl)) addTerm
def scaled {cl : Paint} : Prog false (Cell cl) (c cl) :=
  .comp (.fork (fst (snd config)) sumCell) (.atom (.scale cl))
def row {cl : Paint} : Prog false (Row cl) (a (c cl)) :=
  .tab (snd (snd (fst (fst (.atom .fst))))) scaled
def label {cl : Paint} : Prog false (Label cl) (a (a (c cl))) :=
  .tab (fst (snd (fst (.atom .fst)))) row

/-- Input order is dimensions (local label count, grade count, row volume),
rectangle scale, signed maps in query/label/address order, and the query bank. -/
def readout (cl : Paint) : Prog false (Input cl) (Bank cl) := .tab (fst (.atom .fst)) label

abbrev MapBank := Tape (Tape (Tape (ℕ × ℕ)))
def chart (M : MapBank) (j l : ℕ) := (M.look j (Tape.empty _)).look l (Tape.empty _)
def queryRow (X : Data) (j r : ℕ) := (X.look j (Tape.empty _)).look r (Tape.empty _)
def term (M : MapBank) (X : Data) (l r x j : ℕ) : ℂ :=
  let e := (chart M j l).look x (0,0)
  FreeRectangleEndpointsRAM.signed e.2 ((queryRow X j r).look e.1 0)
def sumTo (M : MapBank) (X : Data) (l r x n : ℕ) := ∑ j ∈ range n, term M X l r x j
def output (W B V : ℕ) (scale : ℂ) (M : MapBank) (X : Data) : Data :=
  Tape.tab W fun l => Tape.tab B fun r => Tape.tab V fun x => scale * sumTo M X l r x X.len

theorem tab {s u : Ty} (n : Prog false s w) (f : Prog false (p s w) u) {a : s.T}
    {k nk unit cap : ℕ} {z : ℕ → u.T} (hn : (run n a).OK k nk cap) (hk : k ≤ cap)
    (hf : ∀ i < k, (run f (a,i)).OK (z i) unit cap) :
    (run (.tab n f) a).OK (Tape.tab k z) (nk+(unit+4)*k+3) cap := by
  have h := (hn.pass (f:=fun l => Bill.tab l u.blank fun i => run f (a,i))
    (Bill.tab_ok (fun _ => unit) k cap u.blank hk hf)).pay (t:=1) (Nat.zero_le cap)
  exact h.mono (by simp; nlinarith) le_rfl

set_option maxRecDepth 1600 in
theorem readout_ok (cl : Paint) (W B V : ℕ) (scale : ℂ) (M : MapBank) (X : Data) :
    (run (readout cl) ((W,B,V),scale,M,X)).OK (output W B V scale M X)
      (600*(W+1)*(B+1)*(V+1)*(X.len+1)) (W+B+V+X.len+4) := by
  let cap := W+B+V+X.len+4
  let input : (Input cl).T := ((W,B,V),scale,M,X)
  have hlabel (l : ℕ) (_ : l < W) : (run label (input,l)).OK
      (Tape.tab B fun r => Tape.tab V fun x => scale*sumTo M X l r x X.len)
      (550*(B+1)*(V+1)*(X.len+1)) cap := by
    have hrow (r : ℕ) (_ : r < B) : (run row ((input,l),r)).OK
        (Tape.tab V fun x => scale*sumTo M X l r x X.len) (500*(V+1)*(X.len+1)) cap := by
      have hcell (x : ℕ) (_ : x < V) : (run scaled (((input,l),r),x)).OK
          (scale*sumTo M X l r x X.len) (450*(X.len+1)) cap := by
        let state : (Cell cl).T := (((input,l),r),x)
        let body (j : ℕ) (z : ℂ) := run addTerm (state,j,z)
        have hs (j : ℕ) (_ : j < X.len) : (body j (sumTo M X l r x j)).OK
            (sumTo M X l r x (j+1)) 360 cap := by
          by_cases he : ((chart M j l).look x (0,0)).2 = 0 <;>
            refine ⟨?_,?_,?_,?_⟩ <;>
            simp [body,state,input,addTerm,signed,value,atEntry,config,maps,common,qindex,lindex,rindex,
              queryRow,chart,term,sumTo,sum_range_succ,FreeRectangleEndpointsRAM.signed,
              fst,snd,get,run,Code.run,Atom.run,Ty.blank,Bill.one,Bill.pay,Bill.pass] at he ⊢ <;> simp [he]
        have hlen : (run count state).OK X.len 25 cap := by
          refine ⟨rfl,?_,?_,?_⟩ <;> simp [count,config,common,len,fst,snd,state,input,run,Code.run,
            Atom.run,Bill.one,Bill.word,Bill.pay,Bill.pass,cap]
          omega
        have hinit : (run (.atom (.cz cl) : Prog false (Cell cl) (c cl)) state).OK
            (sumTo M X l r x 0) 1 cap := by simp [sumTo]; exact Bill.one_ok 0 cap
        have hloop := (hlen.pass (f := fun n =>
            (run (.atom (.cz cl) : Prog false (Cell cl) (c cl)) state).pass
              (fun z => Bill.steps z body n))
            (hinit.pass (Bill.native_steps_ok (v:=sumTo M X l r x) (f:=body) (fun _ => 360)
              X.len cap (by dsimp [cap]; omega) hs))).pay (t:=1) (Nat.zero_le cap)
        have hsum : (run sumCell state).OK (sumTo M X l r x X.len) (390*(X.len+1)) cap :=
          hloop.mono (by simp; omega) le_rfl
        have hscale : (run (fst (snd config) : Prog false (Cell cl) sc) state).OK scale 15 cap := by
          refine ⟨rfl,?_,?_,?_⟩ <;> simp [state,input,fst,snd,config,run,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
        have hp : (run (.fork (fst (snd config)) sumCell) state).OK
            (scale,sumTo M X l r x X.len) (15+(390*(X.len+1)+1)) cap :=
          hscale.pass (hsum.pass (Bill.one_ok _ _))
        let mulCode : Prog false (p sc (c cl)) (c cl) := .atom (.scale cl)
        have hm : (run mulCode (scale,sumTo M X l r x X.len)).OK
            (scale*sumTo M X l r x X.len) 1 cap := Bill.one_ok _ _
        have h := (hp.pass (f:=run mulCode) hm).pay (t:=1) (Nat.zero_le cap)
        exact h.mono (by omega) le_rfl
      have hn : (run (snd (snd (fst (fst (.atom .fst)))) : Prog false (Row cl) w) ((input,l),r)).OK V 15 cap := by
        refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,snd,run,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
      exact (tab _ _ hn (by dsimp [cap]; omega) hcell).mono (by ring_nf; omega) le_rfl
    have hn : (run (fst (snd (fst (.atom .fst))) : Prog false (Label cl) w) (input,l)).OK B 12 cap := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,snd,run,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
    exact (tab _ _ hn (by dsimp [cap]; omega) hrow).mono (by ring_nf; omega) le_rfl
  have hn : (run (fst (.atom .fst) : Prog false (Input cl) w) input).OK W 6 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,run,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
  exact (tab _ _ hn (by dsimp [cap]; omega) hlabel).mono (by ring_nf; omega) le_rfl

theorem output_rectangular (W B V : ℕ) (scale : ℂ) (M : MapBank) (X : Data) :
    Rectangular W B V (output W B V scale M X) := by
  refine ⟨rfl, fun l hl => ⟨?_, fun r hr => ?_⟩⟩ <;>
    simp_all [output,Tape.look_tab]

/-- Each cell is the scaled sum of the same signed pull used by the
physical endpoint router, applied to the prepared query banks. -/
theorem output_at (W B V : ℕ) (scale : ℂ) (M : MapBank) (X : Data) {l r x : ℕ}
    (hl : l < W) (hr : r < B) (hx : x < V) :
    (((output W B V scale M X).look l (Tape.empty _)).look r (Tape.empty _)).look x 0 =
      scale * ∑ j ∈ range X.len,
        FreeRectangleEndpointsRAM.pulled (chart M j l) (queryRow X j r) 1 x := by
  simp [output,Tape.look_tab,hl,hr,hx,sumTo,term,FreeRectangleEndpointsRAM.pulled]

end
end AdaptiveDFT.ChargedRectangleReadoutRAM


