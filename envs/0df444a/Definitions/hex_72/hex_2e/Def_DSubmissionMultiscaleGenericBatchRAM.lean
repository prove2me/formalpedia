-- Prove2me | Definitions.hex_72.hex_2e.Def_DSubmissionMultiscaleGenericBatchRAM
-- name    : DSubmissionMultiscaleGenericBatchRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:32:39.475559+00:00
-- url     : https://prove2.me/theorems/722e1e97-9c70-5dc1-88e6-6e2d60e0fde1
-- title:
--   D module Submission.Multiscale.GenericBatchRAM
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

/-! # Traverse one middle bank with an arbitrary boundary program

Generic-plan copy of AdaptiveNative/PreparedFlatMiddleBatchRAM.lean from the leader's proof tree (credit: original authors); only the boundary program is abstracted.

The packing and extraction stages are the leader's; the linked traversal runs
`GradeBoundaryLinkRAM.normalized exec` for a boundary program `exec` over any
plan type.
-/

namespace Multiscale.GenericBatchRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open AdaptiveDFT
open AdaptiveDFT.AdaptiveAxisPassRAM (ChildPort Signal)
open AdaptiveDFT.MiddleGradeInjectionRAM (Bank Data)
open AdaptiveDFT.MiddleBankPackingRAM (Params Write params)
noncomputable section

abbrev Program := Code false ChildPort
abbrev Traversal (plan : Ty) := p (GradeBoundaryLinkRAM.Plans plan) MiddleGaugeReadoutRAM.Params
abbrev Layout (plan : Ty) := p Params (Traversal plan)
abbrev WithBank (plan : Ty) := p (Layout plan) (Bank .left)
abbrev Input (plan : Ty) := p (Layout plan) Signal

def fst {s u v : Ty} (x : Program s (p u v)) := Code.comp x (.atom .fst)
def snd {s u v : Ty} (x : Program s (p u v)) := Code.comp x (.atom .snd)
def packArgs {plan : Ty} : Program (Input plan) MiddleBankPackingRAM.In :=
  .fork (fst (.atom .fst)) (.atom .snd)
def extractArgs {plan : Ty} : Program (WithBank plan) MiddleBankPackingRAM.Out :=
  .fork (fst (.atom .fst)) (.atom .snd)
def traverseArgs {plan : Ty} : Program (WithBank plan)
    (p (GradeBoundaryLinkRAM.Plans plan) (MiddleGaugeReadoutRAM.Prepared .left)) :=
  let settings := snd (.atom .fst)
  .fork (fst settings) (.fork (snd settings) (.atom .snd))
def pack {plan : Ty} : Program (Input plan) (WithBank plan) :=
  .fork (.atom .fst) (.comp packArgs (.importClosed MiddleBankPackingRAM.pack))
def traverse {plan : Ty} (exec : GradeBoundaryLinkRAM.BoundaryProgram plan) :
    Program (WithBank plan) (WithBank plan) :=
  .fork (.atom .fst) (.comp traverseArgs (GradeBoundaryLinkRAM.normalized exec))
def extract {plan : Ty} : Program (WithBank plan) (a Write) :=
  .comp extractArgs (.importClosed MiddleBankPackingRAM.extract)

def execute {plan : Ty} (exec : GradeBoundaryLinkRAM.BoundaryProgram plan) :
    Program (Input plan) (a Write) := .comp pack (.comp (traverse exec) extract)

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
/-- Compose the packing bill with the linked traversal bill of `exec`
and the occupied-write extraction bill. -/
theorem execute_ok {plan : Ty} (exec : GradeBoundaryLinkRAM.BoundaryProgram plan)
    (h : Handler ChildPort) (W B V slots start pos N cap work : ℕ)
    (Q : (Traversal plan).T) (X : Tape ℂ) (Y : Data)
    (hblock : start+W*slots*V ≤ N) (hV : 0<V)
    (hcap : MiddleBankPackingRAM.cap W B V slots N ≤ cap)
    (ht : ((GradeBoundaryLinkRAM.normalized exec).run h (Q.1,Q.2,
      MiddleBankPackingRAM.packed W B V slots start pos X)).OK Y work cap) :
    ((execute exec).run h ((params W B V slots start pos,Q),X)).OK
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
  have hta : ((traverseArgs : Program (WithBank plan) _).run h (L,U)).OK (Q.1,Q.2,U) 30 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [traverseArgs, fst, snd, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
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
end Multiscale.GenericBatchRAM


