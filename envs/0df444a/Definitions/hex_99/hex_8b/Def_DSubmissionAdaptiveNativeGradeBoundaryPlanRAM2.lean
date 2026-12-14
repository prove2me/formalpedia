-- Prove2me | Definitions.hex_99.hex_8b.Def_DSubmissionAdaptiveNativeGradeBoundaryPlanRAM2
-- name    : DSubmissionAdaptiveNativeGradeBoundaryPlanRAM2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:05:03.270797+00:00
-- url     : https://prove2.me/theorems/998b8323-88d2-5cad-b9fb-6a12a97a67e5
-- title:
--   D module Submission.AdaptiveNative.GradeBoundaryPlanRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_71.hex_13.Def_DSubmissionAdaptiveNativeFreePlanFragmentsRAM2
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Assemble one directed boundary from the two cached families -/

namespace AdaptiveDFT.GradeBoundaryPlanRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open LinearAuxiliaryMatrixRAM (seq pair)
open PreparedBoundaryAssemblyRAM (Fragment Fragments labels)
open PreparedGradeBoundaryRAM (Plan)
open ChargedPreparedPlanRAM (Ranks)
noncomputable section

abbrev Dims := p (p w w) (p w (p w w))
abbrev Caches := p ChargedPlanBankRAM.Cache FreePlanBankRAM.Layers
abbrev Input := p Dims (p Ranks Caches)

def dims (W V m rin rout : ℕ) : Dims.T := ((W,V),m,rin,rout)

def fst {s u v : Ty} (c : Prog false s (p u v)) := c.comp (.atom .fst)
def snd {s u v : Ty} (c : Prog false s (p u v)) := c.comp (.atom .snd)
def get {s t : Ty} (c : Prog false s (a t)) (i : Prog false s w) := (c.fork i).comp (.atom .look)
def queryRanks : Prog false Input Ranks := fst (.atom .snd)
def dimsWV : Prog false Input (p w w) := fst (.atom .fst)
def grades : Prog false Input (p w w) := snd (snd (.atom .fst))
def caches : Prog false Input Caches := snd (.atom .snd)
def head : Prog false Input PreparedBoundaryAssemblyRAM.Header :=
  ((fst dimsWV).fork ((snd grades).fork (snd dimsWV))).fork
    (get queryRanks (fst (snd (.atom .fst))))
def chargedArgs : Prog false Input ChargedPlanFragmentsRAM.Input :=
  (fst caches).fork (((snd grades).fork (snd dimsWV)).fork queryRanks)
def freeArgs : Prog false Input FreePlanFragmentsRAM.Input :=
  (snd caches).fork (grades.fork queryRanks)

def compile : Prog false Input Plan :=
  (head.fork ((chargedArgs.comp ChargedPlanFragmentsRAM.compile).fork
    (freeArgs.comp FreePlanFragmentsRAM.compile))).comp PreparedBoundaryAssemblyRAM.compileBoth

def fragments (L a m f rin rout V : ℕ) (ha : Even a) (R : Ranks.T) (F : FreePlanBankRAM.Layers.T) : Fragments.T :=
  TapeConcatRAM.appended Fragment.blank (ChargedPlanFragmentsRAM.output L a m f rout V ha R)
    (FreePlanFragmentsRAM.output F rin rout R)
def output (L a m f rin rout V W : ℕ) (ha : Even a) (R : Ranks.T) (F : FreePlanBankRAM.Layers.T) : Plan.T :=
  PreparedBoundaryAssemblyRAM.output W rout V (R.look m (Tape.empty _)) (fragments L a m f rin rout V ha R F)
def assemblyWork (W : ℕ) (P : Fragments.T) :=
  let N := (PreparedBoundaryAssemblyRAM.records P).len
  500*(N+1)*(P.len+1)+500*(W+1)*(N+1)^2+80*(P.len+1)+205
def assemblyCap (W : ℕ) (P : Fragments.T) :=
  2*W+(PreparedBoundaryAssemblyRAM.records P).len+P.len+10
def work (L a m f rin rout V W : ℕ) (ha : Even a) (R : Ranks.T) (F : FreePlanBankRAM.Layers.T) :=
  ChargedPlanFragmentsRAM.work L a m+FreePlanFragmentsRAM.work F m+
    assemblyWork W (fragments L a m f rin rout V ha R F)+100
def cap (L a m f rin rout V W : ℕ) (ha : Even a) (R : Ranks.T) (F : FreePlanBankRAM.Layers.T) :=
  max (ChargedPlanFragmentsRAM.cap L a m f)
    (max (FreePlanFragmentsRAM.cap F m) (assemblyCap W (fragments L a m f rin rout V ha R F)))

theorem compile_ok (L a m f rin rout V W : ℕ) (ha : Even a) (R : Ranks.T) (F : FreePlanBankRAM.Layers.T)
    (hm : 0 < m) (hW : (a+2)^L≤W)
    (hF : ∀ t < F.len, ∀ i < (FreePlanFragmentsRAM.atLayer F t).len,
      FreeRectangleCacheRAM.Fits m W (FreePlanFragmentsRAM.atRow F t i)) :
    (run compile (dims W V m rin rout,R,ChargedPlanBankRAM.family L a m f ha,F)).OK
      (output L a m f rin rout V W ha R F) (work L a m f rin rout V W ha R F)
      (cap L a m f rin rout V W ha R F) := by
  let C := cap L a m f rin rout V W ha R F
  let U : Input.T := (dims W V m rin rout,R,ChargedPlanBankRAM.family L a m f ha,F)
  let id := R.look m (Tape.empty _)
  let A := ChargedPlanFragmentsRAM.output L a m f rout V ha R
  let B := FreePlanFragmentsRAM.output F rin rout R
  have hC : ChargedPlanFragmentsRAM.cap L a m f≤C := le_max_left _ _
  have hFcap : FreePlanFragmentsRAM.cap F m≤C := (le_max_left _ _).trans (le_max_right _ _)
  have hAcap : assemblyCap W (fragments L a m f rin rout V ha R F)≤C := (le_max_right _ _).trans (le_max_right _ _)
  have hh : (run head U).OK ((W,rout,V),id) 31 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;>
      simp [head,fst,snd,get,queryRanks,dimsWV,grades,U,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hA : (run chargedArgs U).OK (ChargedPlanBankRAM.family L a m f ha,(rout,V),R) 30 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;>
      simp [chargedArgs,fst,snd,caches,dimsWV,grades,queryRanks,U,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hB : (run freeArgs U).OK (F,(rin,rout),R) 23 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;>
      simp [freeArgs,fst,snd,caches,grades,queryRanks,U,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hc := seq hA ((ChargedPlanFragmentsRAM.compile_ok L a m f rout V ha R hm).mono le_rfl hC)
  have hf := seq hB ((FreePlanFragmentsRAM.compile_ok F m W rin rout R hF).mono le_rfl hFcap)
  have hcoordA (i : ℕ) (hi : i<A.len) (j : ℕ) (hj : j<(labels A i).len) : (labels A i).look j 0<W :=
    (ChargedPlanFragmentsRAM.labels_bound L a m f rout V ha R hi hj).trans_le hW
  have hcoordB (i : ℕ) (hi : i<B.len) (j : ℕ) (hj : j<(labels B i).len) : (labels B i).look j 0<W :=
    FreePlanFragmentsRAM.labels_bound F m W rin rout R hF hi hj
  have hb := (PreparedBoundaryAssemblyRAM.compileBoth_ok W rout V id A B hcoordA hcoordB).mono le_rfl hAcap
  exact (seq (pair hh (pair hc hf)) hb).mono (by unfold work assemblyWork; dsimp only [A,B,fragments]; omega) le_rfl

end
end AdaptiveDFT.GradeBoundaryPlanRAM


