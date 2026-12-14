-- Prove2me | Definitions.hex_70.hex_15.Def_DSubmissionMultiscaleGenericStepRAM
-- name    : DSubmissionMultiscaleGenericStepRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:40:37.657072+00:00
-- url     : https://prove2.me/theorems/7015ee71-5874-5a77-bc79-f2304124742f
-- title:
--   D module Submission.Multiscale.GenericStepRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_d4.hex_84.Def_DSubmissionMultiscaleGenericCanonicalRAM
import Definitions.hex_1c.hex_c9.Def_DSubmissionAdaptiveNativeAdaptivePreparedStepRAM
import Definitions.hex_b6.hex_31.Def_DSubmissionMultiscaleBoundaryRAM
import Definitions.hex_19.hex_39.Def_DSubmissionAdaptiveNativeGradeBoundaryLinkRAM
import Definitions.hex_4b.hex_8e.Def_DSubmissionRootFreePaintRAM
import Definitions.hex_3e.hex_f9.Def_DSubmissionAdaptiveNativeAdaptiveAxisPassRAM
import Definitions.hex_52.hex_b0.Def_DSubmissionAdaptiveNativeAdaptiveRootFreeDriver
import Definitions.hex_11.hex_50.Def_DSubmissionAdaptiveNativeFlatMiddleSchedulerRAM
import Definitions.hex_b7.hex_66.Def_DSubmissionAdaptiveNativeMiddleGradeInjectionRAM
import Definitions.hex_72.hex_2e.Def_DSubmissionMultiscaleGenericBatchRAM
import Definitions.hex_cc.hex_fc.Def_DSubmissionMultiscaleGenericSchedulerRAM
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_b6.hex_cc.Def_DSubmissionCompilerLayout
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Assemble a planner with the flat Walsh step for any boundary program

Generic-plan copy of AdaptiveNative/AdaptivePreparedStepRAM.lean from the leader's proof tree (credit: original authors); only the boundary program is abstracted.

The planner runs once at each recursion node and the scheduler reuses its
immutable traversal across complete and partial middle banks. Unlike the
original, there is no `visits` callback list: the per-bank hypothesis carries
the full bank cost `bankWork b j` (callback prices folded in by the caller).
`AdaptivePreparedStepRAM.ordinary` and `closed_tight_can` are plan-independent
and reused from the original.
-/

namespace Multiscale.GenericStepRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open AdaptiveDFT
open AdaptiveDFT.AdaptiveAxisPassRAM (Signal ChildPort)
open AdaptiveDFT.AdaptiveRootFreeDriver (Input OpenWalsh input output)
open AdaptiveDFT.FlatMiddleSchedulerRAM (Dims dims chunks capacity peak RowWalsh)
open Multiscale.GenericSchedulerRAM (packet)
open Multiscale.GenericBatchRAM (Traversal)
open AdaptiveDFT.AdaptivePreparedStepRAM (ordinary)
open AdaptiveDFT.MiddleGradeInjectionRAM (Data)
open Finset
noncomputable section

abbrev Preparation (plan : Ty) := p (p w Dims) (Traversal plan)
abbrev Prepared (plan : Ty) := p (Preparation plan) Signal

/-- The planner output (`AdaptivePreparedStepRAM.plan` in the original). -/
def preparation {plan : Ty} (tail W B V S : ℕ) (Q : (Traversal plan).T) : (Preparation plan).T :=
  ((tail,dims W B V S),Q)

def fst {u v t : Ty} (f : Code false ChildPort u (p v t)) := f.comp (.atom .fst)
def snd {u v t : Ty} (f : Code false ChildPort u (p v t)) := f.comp (.atom .snd)

def wire {plan : Ty} : Code false ChildPort (Prepared plan) (GenericSchedulerRAM.FinalInput plan) :=
  let header := fst (.atom .fst)
  .fork (fst header) (.fork (snd header) (.fork (snd (.atom .fst)) (.atom .snd)))

/-- Connect one fixed closed planner to the open Walsh scheduler of `exec`. -/
def step {plan : Ty} (exec : GradeBoundaryLinkRAM.BoundaryProgram plan)
    (prepare : Prog false w (Preparation plan)) : OpenWalsh :=
  .comp (.fork (.comp (.atom .fst) (.importClosed prepare)) (.atom .snd))
    (.comp wire (GenericSchedulerRAM.solve exec))

theorem seq {u v t : Ty} {h : Handler ChildPort}
    {f : Code false ChildPort u v} {g : Code false ChildPort v t}
    {x : u.T} {y : v.T} {z : t.T} {a b cap : ℕ} (hf : (f.run h x).OK y a cap)
    (hg : (g.run h y).OK z b cap) : ((f.comp g).run h x).OK z (a+b+1) cap :=
  (hf.pass hg).pay (Nat.zero_le cap)

theorem pair {u v t : Ty} {h : Handler ChildPort}
    {f : Code false ChildPort u v} {g : Code false ChildPort u t}
    {x : u.T} {y : v.T} {z : t.T} {a b cap : ℕ} (hf : (f.run h x).OK y a cap)
    (hg : (g.run h x).OK z b cap) : ((f.fork g).run h x).OK (y,z) (a+(b+1)) cap :=
  hf.pass (hg.pass (Bill.one_ok _ cap))

/-- The scheduler invoices the complete traversal of `exec` once for every
block and chunk; `bankWork b j` is that traversal's full bill. -/
theorem step_ok {plan : Ty} (exec : GradeBoundaryLinkRAM.BoundaryProgram plan)
    (prepare : Prog false w (Preparation plan)) (h : Handler ChildPort)
    (low tail W B S K cap prepareWork : ℕ) (Q : (Traversal plan).T)
    (v : Binary.Bits (low+tail) → ℂ) (Y : ℕ → ℕ → Data) (bankWork : ℕ → ℕ → ℕ)
    (hprep : (run prepare (low+tail)).OK (preparation tail W B (2^low) S Q) prepareWork cap)
    (hW : 0<W) (hB : 0<B) (hS : B≤S) (hN : 2^(low+tail)=K*capacity W (2^low) S)
    (hcap : peak W B (2^low) S (2^(low+tail))≤cap)
    (hfinal : 2^(low+tail)+2^low*2^tail+tail+4≤cap)
    (ht : ∀ b<K, ∀ j<chunks B S, ((GradeBoundaryLinkRAM.normalized exec).run h (Q.1,Q.2,
      MiddleBankPackingRAM.packed W B (2^low) S (b*capacity W (2^low) S) (j*B)
        ((Binary.bits (low+tail)).tape v))).OK (Y b j) (bankWork b j) cap)
    (hY : RowWalsh low W B S K ((Binary.bits (low+tail)).tape v) Y) :
    ((step exec prepare).run h (input (low+tail) v)).OK (output (low+tail) v)
      (ordinary prepareWork (low+tail) tail B S K bankWork) cap := by
  let X := (Binary.bits (low+tail)).tape v
  let z : Input.T := (low+tail,X)
  let u := preparation tail W B (2^low) S Q
  have hWidth : ((Code.atom .fst : Code false ChildPort Input w).run h z).OK (low+tail) 1 cap :=
    Bill.one_ok _ _
  have hp := seq hWidth (g := .importClosed prepare) (hprep.pay (t := 1) (Nat.zero_le cap))
  have hX : ((Code.atom .snd : Code false ChildPort Input Signal).run h z).OK X 1 cap :=
    Bill.one_ok _ _
  have hw : ((wire : Code false ChildPort (Prepared plan) _).run h (u,X)).OK
      (tail,packet W B (2^low) S Q X) 25 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [wire,fst,snd,u,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hs := GenericCanonicalRAM.scheduled_ok exec h low tail W B S K cap Q v Y
    bankWork hW hB hS hN hcap hfinal ht hY
  apply (seq (pair hp hX) (seq hw hs)).mono ?_ le_rfl
  unfold ordinary
  omega

/-- `step_ok` at a width `k` split as `low+tail`, the shape the leader's
`AdaptiveRootFreeKernelRAM.scheduled_step` consumes. -/
theorem step_ok_at {plan : Ty} (exec : GradeBoundaryLinkRAM.BoundaryProgram plan)
    (prepare : Prog false w (Preparation plan)) (h : Handler ChildPort)
    (k low tail W B S K cap prepareWork : ℕ) (hk : low+tail=k) (Q : (Traversal plan).T)
    (v : Binary.Bits k → ℂ) (Y : ℕ → ℕ → Data) (bankWork : ℕ → ℕ → ℕ)
    (hprep : (run prepare k).OK (preparation tail W B (2^low) S Q) prepareWork cap)
    (hW : 0<W) (hB : 0<B) (hS : B≤S) (hN : 2^k=K*capacity W (2^low) S)
    (hcap : peak W B (2^low) S (2^k)≤cap)
    (hfinal : 2^k+2^low*2^tail+tail+4≤cap)
    (ht : ∀ b<K, ∀ j<chunks B S, ((GradeBoundaryLinkRAM.normalized exec).run h (Q.1,Q.2,
      MiddleBankPackingRAM.packed W B (2^low) S (b*capacity W (2^low) S) (j*B)
        ((Binary.bits k).tape v))).OK (Y b j) (bankWork b j) cap)
    (hY : RowWalsh low W B S K ((Binary.bits k).tape v) Y) :
    ((step exec prepare).run h (input k v)).OK (output k v)
      (ordinary prepareWork k tail B S K bankWork) cap := by
  subst k
  exact step_ok exec prepare h low tail W B S K cap prepareWork Q v Y bankWork
    hprep hW hB hS hN hcap hfinal ht hY

/-- Instantiation check with the multiscale boundary executor. -/
example (prepare : Prog false w (Preparation Multiscale.BoundaryRAM.Plan)) : OpenWalsh :=
  step Multiscale.BoundaryRAM.execute prepare

example : True := by
  have := @step_ok _ Multiscale.BoundaryRAM.execute
  have := @step_ok_at _ Multiscale.BoundaryRAM.execute
  trivial

end
end Multiscale.GenericStepRAM


