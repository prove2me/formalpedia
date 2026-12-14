-- Prove2me | Definitions.hex_e0.hex_63.Def_DSubmissionCubeGenericStackBatch
-- name    : DSubmissionCubeGenericStackBatch
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:16:41.066267+00:00
-- url     : https://prove2.me/theorems/e0631066-cfdf-5b7a-b7c4-061a70f2d20f
-- title:
--   D module Submission.Cube.GenericStackBatch
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_2e.hex_7d.Def_DSubmissionAdaptiveNativePreparedFlatMiddleBatchRAM
import Definitions.hex_19.hex_39.Def_DSubmissionAdaptiveNativeGradeBoundaryLinkRAM
import Definitions.hex_3e.hex_f9.Def_DSubmissionAdaptiveNativeAdaptiveAxisPassRAM
import Definitions.hex_1b.hex_d8.Def_DSubmissionAdaptiveNativeMiddleBankPackingRAM
import Definitions.hex_b7.hex_66.Def_DSubmissionAdaptiveNativeMiddleGradeInjectionRAM
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_b6.hex_cc.Def_DSubmissionCompilerLayout
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Run one packed bank with an arbitrary bank program

Generic-plan copy of AdaptiveNative/PreparedFlatMiddleBatchRAM.lean from the leader's proof tree (credit: original authors); only the bank program is abstracted.

This is `Multiscale/GenericBatchRAM.lean` with one more abstraction step: the
linked middle traversal `GradeBoundaryLinkRAM.normalized exec` is replaced by an
arbitrary bank program `bank : Code false ChildPort (p plan (Bank .left)) (Bank .left)`
over any plan type. The packing and extraction stages are the leader's. The
multiscale stack is the special case `plan := Traversal`, `bank := normalized exec`
(up to the pairing of the plan with the packed bank).
-/

namespace Cube.GenericBatchRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open AdaptiveDFT
open AdaptiveDFT.AdaptiveAxisPassRAM (ChildPort Signal)
open AdaptiveDFT.MiddleGradeInjectionRAM (Bank Data)
open AdaptiveDFT.MiddleBankPackingRAM (Params Write params)
noncomputable section

abbrev Program := Code false ChildPort
/-- A program that transforms one packed bank, given its (reusable) plan. -/
abbrev BankProgram (plan : Ty) := Code false ChildPort (p plan (Bank .left)) (Bank .left)
abbrev Layout (plan : Ty) := p Params plan
abbrev WithBank (plan : Ty) := p (Layout plan) (Bank .left)
abbrev Input (plan : Ty) := p (Layout plan) Signal

def fst {s u v : Ty} (x : Program s (p u v)) := Code.comp x (.atom .fst)
def snd {s u v : Ty} (x : Program s (p u v)) := Code.comp x (.atom .snd)
def packArgs {plan : Ty} : Program (Input plan) MiddleBankPackingRAM.In :=
  .fork (fst (.atom .fst)) (.atom .snd)
def extractArgs {plan : Ty} : Program (WithBank plan) MiddleBankPackingRAM.Out :=
  .fork (fst (.atom .fst)) (.atom .snd)
def bankArgs {plan : Ty} : Program (WithBank plan) (p plan (Bank .left)) :=
  .fork (snd (.atom .fst)) (.atom .snd)
def pack {plan : Ty} : Program (Input plan) (WithBank plan) :=
  .fork (.atom .fst) (.comp packArgs (.importClosed MiddleBankPackingRAM.pack))
def traverse {plan : Ty} (bank : BankProgram plan) :
    Program (WithBank plan) (WithBank plan) :=
  .fork (.atom .fst) (.comp bankArgs bank)
def extract {plan : Ty} : Program (WithBank plan) (a Write) :=
  .comp extractArgs (.importClosed MiddleBankPackingRAM.extract)

def execute {plan : Ty} (bank : BankProgram plan) :
    Program (Input plan) (a Write) := .comp pack (.comp (traverse bank) extract)

theorem seq {s t u : Ty} {h : Handler ChildPort} {f : Program s t} {g : Program t u}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (f.run h x).OK y k cap)
    (hg : (g.run h y).OK z l cap) : ((f.comp g).run h x).OK z (k+l+1) cap :=
  (hf.pass hg).pay (Nat.zero_le cap)
theorem pair {s t u : Ty} {h : Handler ChildPort}
    {f : Program s t} {g : Program s u}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (f.run h x).OK y k cap)
    (hg : (g.run h x).OK z l cap) : ((f.fork g).run h x).OK (y,z) (k+(l+1)) cap :=
  hf.pass (hg.pass (Bill.one_ok _ cap))

set_option maxHeartbeats 900000 in
/-- Compose the packing bill with the bill of the bank program
and the occupied-write extraction bill. -/
theorem execute_ok {plan : Ty} (bank : BankProgram plan)
    (h : Handler ChildPort) (W B V slots start pos N cap work : ℕ)
    (Q : plan.T) (X : Tape ℂ) (Y : Data)
    (hblock : start+W*slots*V ≤ N) (hV : 0<V)
    (hcap : MiddleBankPackingRAM.cap W B V slots N ≤ cap)
    (ht : (bank.run h (Q, MiddleBankPackingRAM.packed W B V slots start pos X)).OK Y work cap) :
    ((execute bank).run h ((params W B V slots start pos,Q),X)).OK
      (MiddleBankPackingRAM.entries W B V slots start pos Y)
      (work + 300*(W+1)*(B+1)*(V+1) + 300*(W*MiddleBankPackingRAM.count B slots pos*V+1) + 100) cap := by
  let R := params W B V slots start pos
  let L : (Layout plan).T := (R,Q)
  let U := MiddleBankPackingRAM.packed W B V slots start pos X
  have hpa : ((packArgs : Program (Input plan) _).run h (L,X)).OK (R,X) 5 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [packArgs, fst, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
  have hpb := ((MiddleBankPackingRAM.pack_ok W B V slots start pos N X hblock).mono le_rfl hcap).pay
    (t := 1) (Nat.zero_le cap)
  have hp := seq hpa (g := .importClosed MiddleBankPackingRAM.pack) hpb
  have hp' := pair (h := h) (x := (L,X)) (f := (.atom .fst : Program (Input plan) (Layout plan)))
    (Bill.one_ok L cap) hp
  have hta : ((bankArgs : Program (WithBank plan) _).run h (L,U)).OK (Q,U) 5 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [bankArgs, snd, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
  have htravel := seq hta ht
  have htravel' := pair (h := h) (x := (L,U)) (f := (.atom .fst : Program (WithBank plan) (Layout plan)))
    (Bill.one_ok L cap) htravel
  have hea : ((extractArgs : Program (WithBank plan) _).run h (L,Y)).OK (R,Y) 5 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [extractArgs, fst, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
  have heb := ((MiddleBankPackingRAM.extract_ok W B V slots start pos N Y hblock hV).mono le_rfl hcap).pay
    (t := 1) (Nat.zero_le cap)
  have hextract := seq hea (g := .importClosed MiddleBankPackingRAM.extract) heb
  exact (seq hp' (seq htravel' hextract)).mono (by omega) le_rfl

end
end Cube.GenericBatchRAM


