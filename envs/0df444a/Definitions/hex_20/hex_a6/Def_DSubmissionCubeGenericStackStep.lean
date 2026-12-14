-- Prove2me | Definitions.hex_20.hex_a6.Def_DSubmissionCubeGenericStackStep
-- name    : DSubmissionCubeGenericStackStep
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:23:57.080394+00:00
-- url     : https://prove2.me/theorems/20a6019a-6e70-58b3-822c-cf2ef37dc5b1
-- title:
--   D module Submission.Cube.GenericStackStep
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_69.hex_5c.Def_DSubmissionCubeGenericStackCanonical
import Definitions.hex_1c.hex_c9.Def_DSubmissionAdaptiveNativeAdaptivePreparedStepRAM
import Definitions.hex_19.hex_39.Def_DSubmissionAdaptiveNativeGradeBoundaryLinkRAM
import Definitions.hex_4b.hex_8e.Def_DSubmissionRootFreePaintRAM
import Definitions.hex_3e.hex_f9.Def_DSubmissionAdaptiveNativeAdaptiveAxisPassRAM
import Definitions.hex_52.hex_b0.Def_DSubmissionAdaptiveNativeAdaptiveRootFreeDriver
import Definitions.hex_11.hex_50.Def_DSubmissionAdaptiveNativeFlatMiddleSchedulerRAM
import Definitions.hex_b7.hex_66.Def_DSubmissionAdaptiveNativeMiddleGradeInjectionRAM
import Definitions.hex_e0.hex_63.Def_DSubmissionCubeGenericStackBatch
import Definitions.hex_44.hex_e4.Def_DSubmissionCubeGenericStackScheduler
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_b6.hex_cc.Def_DSubmissionCompilerLayout
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Assemble a planner with the flat Walsh step for any bank program

Generic-plan copy of AdaptiveNative/AdaptivePreparedStepRAM.lean from the leader's proof tree (credit: original authors); only the bank program is abstracted (via Multiscale/GenericStepRAM.lean).

The planner runs once at each recursion node and the scheduler reuses its
immutable plan across all packed banks. There is no `visits` callback list:
the per-bank hypothesis carries the full bank cost `bankWork b j` (callback
prices folded in by the caller). `AdaptivePreparedStepRAM.ordinary` is
plan-independent and reused from the original.

For the full cube (`B = S = 2^m`, one chunk per bank) `step_ok_full` states the
step with the chunk index removed: `chunks S S = 1`.
-/

namespace Cube.GenericStepRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open AdaptiveDFT
open AdaptiveDFT.AdaptiveAxisPassRAM (Signal ChildPort)
open AdaptiveDFT.AdaptiveRootFreeDriver (Input OpenWalsh input output)
open AdaptiveDFT.FlatMiddleSchedulerRAM (Dims dims chunks capacity peak RowWalsh)
open Cube.GenericSchedulerRAM (packet)
open Cube.GenericBatchRAM (BankProgram)
open AdaptiveDFT.AdaptivePreparedStepRAM (ordinary)
open AdaptiveDFT.MiddleGradeInjectionRAM (Data)
open Finset
noncomputable section

abbrev Preparation (plan : Ty) := p (p w Dims) plan
abbrev Prepared (plan : Ty) := p (Preparation plan) Signal

/-- The planner output (`AdaptivePreparedStepRAM.plan` in the original). -/
def preparation {plan : Ty} (tail W B V S : ℕ) (Q : plan.T) : (Preparation plan).T :=
  ((tail,dims W B V S),Q)

def fst {u v t : Ty} (f : Code false ChildPort u (p v t)) := f.comp (.atom .fst)
def snd {u v t : Ty} (f : Code false ChildPort u (p v t)) := f.comp (.atom .snd)

def wire {plan : Ty} : Code false ChildPort (Prepared plan) (GenericSchedulerRAM.FinalInput plan) :=
  let header := fst (.atom .fst)
  .fork (fst header) (.fork (snd header) (.fork (snd (.atom .fst)) (.atom .snd)))

/-- Connect one fixed closed planner to the open Walsh scheduler of `bank`. -/
def step {plan : Ty} (bank : BankProgram plan)
    (prepare : Prog false w (Preparation plan)) : OpenWalsh :=
  .comp (.fork (.comp (.atom .fst) (.importClosed prepare)) (.atom .snd))
    (.comp wire (GenericSchedulerRAM.solve bank))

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

/-- The scheduler invoices the bank program once for every block and chunk;
`bankWork b j` is that run's full bill. -/
theorem step_ok {plan : Ty} (bank : BankProgram plan)
    (prepare : Prog false w (Preparation plan)) (h : Handler ChildPort)
    (low tail W B S K cap prepareWork : ℕ) (Q : plan.T)
    (v : Binary.Bits (low+tail) → ℂ) (Y : ℕ → ℕ → Data) (bankWork : ℕ → ℕ → ℕ)
    (hprep : (run prepare (low+tail)).OK (preparation tail W B (2^low) S Q) prepareWork cap)
    (hW : 0<W) (hB : 0<B) (hS : B≤S) (hN : 2^(low+tail)=K*capacity W (2^low) S)
    (hcap : peak W B (2^low) S (2^(low+tail))≤cap)
    (hfinal : 2^(low+tail)+2^low*2^tail+tail+4≤cap)
    (ht : ∀ b<K, ∀ j<chunks B S, (bank.run h (Q,
      MiddleBankPackingRAM.packed W B (2^low) S (b*capacity W (2^low) S) (j*B)
        ((Binary.bits (low+tail)).tape v))).OK (Y b j) (bankWork b j) cap)
    (hY : RowWalsh low W B S K ((Binary.bits (low+tail)).tape v) Y) :
    ((step bank prepare).run h (input (low+tail) v)).OK (output (low+tail) v)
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
  have hs := GenericCanonicalRAM.scheduled_ok bank h low tail W B S K cap Q v Y
    bankWork hW hB hS hN hcap hfinal ht hY
  apply (seq (pair hp hX) (seq hw hs)).mono ?_ le_rfl
  unfold ordinary
  omega

/-- `step_ok` at a width `k` split as `low+tail`, the shape the leader's
`AdaptiveRootFreeKernelRAM.scheduled_step` consumes. -/
theorem step_ok_at {plan : Ty} (bank : BankProgram plan)
    (prepare : Prog false w (Preparation plan)) (h : Handler ChildPort)
    (k low tail W B S K cap prepareWork : ℕ) (hk : low+tail=k) (Q : plan.T)
    (v : Binary.Bits k → ℂ) (Y : ℕ → ℕ → Data) (bankWork : ℕ → ℕ → ℕ)
    (hprep : (run prepare k).OK (preparation tail W B (2^low) S Q) prepareWork cap)
    (hW : 0<W) (hB : 0<B) (hS : B≤S) (hN : 2^k=K*capacity W (2^low) S)
    (hcap : peak W B (2^low) S (2^k)≤cap)
    (hfinal : 2^k+2^low*2^tail+tail+4≤cap)
    (ht : ∀ b<K, ∀ j<chunks B S, (bank.run h (Q,
      MiddleBankPackingRAM.packed W B (2^low) S (b*capacity W (2^low) S) (j*B)
        ((Binary.bits k).tape v))).OK (Y b j) (bankWork b j) cap)
    (hY : RowWalsh low W B S K ((Binary.bits k).tape v) Y) :
    ((step bank prepare).run h (input k v)).OK (output k v)
      (ordinary prepareWork k tail B S K bankWork) cap := by
  subst k
  exact step_ok bank prepare h low tail W B S K cap prepareWork Q v Y bankWork
    hprep hW hB hS hN hcap hfinal ht hY

/-! ## One chunk per bank (`B = S`) -/

theorem chunks_self {S : ℕ} (hS : 0 < S) : chunks S S = 1 := by
  unfold chunks
  rw [Nat.div_eq_of_lt (by omega)]

/-- The ordinary bill with one chunk per bank: the chunk sum is the single
term `j = 0`. -/
theorem ordinary_self (prepareWork k tail S K : ℕ) (hS : 0 < S) (bankWork : ℕ → ℕ → ℕ) :
    ordinary prepareWork k tail S S K bankWork =
      prepareWork+9000*(2^k+1)+96*(2^k+1)*(tail+1)+80+∑ b ∈ range K, bankWork b 0 := by
  unfold ordinary
  rw [chunks_self hS]
  simp

/-- The step for the full cube packing: `B = S` grade slots per bank, one chunk
per bank (the bank of block `b` starts at `b · capacity` and position `0`). -/
theorem step_ok_full {plan : Ty} (bank : BankProgram plan)
    (prepare : Prog false w (Preparation plan)) (h : Handler ChildPort)
    (k low tail W S K cap prepareWork : ℕ) (hk : low+tail=k) (Q : plan.T)
    (v : Binary.Bits k → ℂ) (Y : ℕ → Data) (bankWork : ℕ → ℕ)
    (hprep : (run prepare k).OK (preparation tail W S (2^low) S Q) prepareWork cap)
    (hW : 0<W) (hS : 0<S) (hN : 2^k=K*capacity W (2^low) S)
    (hcap : peak W S (2^low) S (2^k)≤cap)
    (hfinal : 2^k+2^low*2^tail+tail+4≤cap)
    (ht : ∀ b<K, (bank.run h (Q,
      MiddleBankPackingRAM.packed W S (2^low) S (b*capacity W (2^low) S) 0
        ((Binary.bits k).tape v))).OK (Y b) (bankWork b) cap)
    (hY : RowWalsh low W S S K ((Binary.bits k).tape v) (fun b _ => Y b)) :
    ((step bank prepare).run h (input k v)).OK (output k v)
      (prepareWork+9000*(2^k+1)+96*(2^k+1)*(tail+1)+80+∑ b ∈ Finset.range K, bankWork b) cap := by
  have hc := chunks_self hS
  have h := step_ok_at bank prepare h k low tail W S S K cap prepareWork hk Q v (fun b _ => Y b)
    (fun b _ => bankWork b) hprep hW hS le_rfl hN hcap hfinal
    (fun b hb j hj => by
      have hj0 : j = 0 := by rw [hc] at hj; omega
      subst hj0
      simpa using ht b hb) hY
  rwa [ordinary_self _ _ _ _ _ hS] at h

/-- Instantiation check: the identity on the packed bank is a bank program. -/
example (prepare : Prog false w (Preparation w)) : OpenWalsh :=
  step (plan := w) (.atom .snd) prepare

end
end Cube.GenericStepRAM


