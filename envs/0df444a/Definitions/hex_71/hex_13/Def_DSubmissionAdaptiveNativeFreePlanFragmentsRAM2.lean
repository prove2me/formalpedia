-- Prove2me | Definitions.hex_71.hex_13.Def_DSubmissionAdaptiveNativeFreePlanFragmentsRAM2
-- name    : DSubmissionAdaptiveNativeFreePlanFragmentsRAM2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:04:34.421896+00:00
-- url     : https://prove2.me/theorems/71139cc7-43cf-5e3b-a15d-05fcf68c327b
-- title:
--   D module Submission.AdaptiveNative.FreePlanFragmentsRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_7f.hex_34.Def_DSubmissionAdaptiveNativeFreePlanBankRAM
import Definitions.hex_d3.hex_e7.Def_DSubmissionAdaptiveNativeChargedPlanFragmentsRAM2
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Emit the free fragments of one directed grade boundary

The cache banks have already been prepared. This program attaches only the
grade information and keeps the destination indices in the original order.
-/

namespace AdaptiveDFT.FreePlanFragmentsRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open LinearAuxiliaryMatrixRAM (seq pair tabulate)
open FreePlanBankRAM (Layers)
open FreeRectangleCacheRAM (Result Fits)
open ChargedPlanFragmentsRAM (Grades)
open ChargedPreparedPlanRAM (Ranks)
open PreparedBoundaryAssemblyRAM (Fragment Fragments labels)
open TapeConcatRAM (prefixTape)
noncomputable section

abbrev Input := p Layers Grades
abbrev Layer := p (a Result) Grades

def fst {s u v : Ty} (c : Prog false s (p u v)) := c.comp (.atom .fst)
def snd {s u v : Ty} (c : Prog false s (p u v)) := c.comp (.atom .snd)
def get {s t : Ty} (c : Prog false s (a t)) (i : Prog false s w) := (c.fork i).comp (.atom .look)
def len {s t : Ty} (c : Prog false s (a t)) := c.comp (.atom .len)
def rowArgs : Prog false (p Layer w) FreeRectangleCacheRAM.AtGrade :=
  (get (fst (.atom .fst)) (.atom .snd)).fork (snd (.atom .fst))
def putLayer : Prog false Layer Fragments := .tab (len (.atom .fst)) (rowArgs.comp FreeRectangleCacheRAM.fragment)
def layerArgs : Prog false (p Input w) Layer :=
  (get (fst (.atom .fst)) (.atom .snd)).fork (snd (.atom .fst))
def layers : Prog false Input (a Fragments) := .tab (len (.atom .fst)) (layerArgs.comp putLayer)

def compile : Prog false Input Fragments := layers.comp TapeConcatRAM.flatten

def atLayer (F : Layers.T) (t : ℕ) := F.look t (Tape.empty _)
def atRow (F : Layers.T) (t i : ℕ) := (atLayer F t).look i Result.blank
def emitted (F : Layers.T) (rin rout : ℕ) (R : Ranks.T) :=
  Tape.tab F.len fun t => Tape.tab (atLayer F t).len fun i =>
    (run FreeRectangleCacheRAM.fragment (atRow F t i,(rin,rout),R)).val
def output (F : Layers.T) (rin rout : ℕ) (R : Ranks.T) : Fragments.T :=
  prefixTape Fragment.blank (emitted F rin rout R) F.len
def count (F : Layers.T) := ∑ i ∈ range F.len, (atLayer F i).len
def work (F : Layers.T) (m : ℕ) := (F.len+1)*(count F+1)*(100*(m+1)+550)
def cap (F : Layers.T) (m : ℕ) := F.len+count F+m+5

theorem output_len (F : Layers.T) (rin rout : ℕ) (R : Ranks.T) :
    (output F rin rout R).len=count F := by
  rw [output,TapeConcatRAM.prefix_len]
  exact sum_congr rfl fun i hi => by simp [emitted,Tape.look_tab,mem_range.mp hi]

theorem compile_ok (F : Layers.T) (m W rin rout : ℕ) (R : Ranks.T)
    (hF : ∀ t<F.len, ∀ i<(atLayer F t).len, Fits m W (atRow F t i)) :
    (run compile (F,(rin,rout),R)).OK (output F rin rout R) (work F m) (cap F m) := by
  let C := cap F m
  let U : Input.T := (F,(rin,rout),R)
  let h := 75*(m+1)+360
  have hlen : F.len≤C := by dsimp only [C,cap]; omega
  have hm : m+1≤C := by dsimp only [C,cap]; omega
  have hL : (run (len (.atom .fst) : Prog false Input w) U).OK F.len 3 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [len,U,Code.run,Atom.run,Bill.one,Bill.word,Bill.pass,Bill.pay,hlen]
  have hLayer (t : ℕ) (ht : t<F.len) : (run (layerArgs.comp putLayer) (U,t)).OK
      (Tape.tab (atLayer F t).len fun i => (run FreeRectangleCacheRAM.fragment
        (atRow F t i,(rin,rout),R)).val) ((count F+1)*h) C := by
    let S := atLayer F t
    let V : Layer.T := (S,(rin,rout),R)
    have hS : S.len≤count F := single_le_sum (f:=fun t => (atLayer F t).len) (fun _ _ => Nat.zero_le _) (mem_range.mpr ht)
    have hC : S.len≤C := hS.trans (by dsimp only [C,cap]; omega)
    have ha : (run layerArgs (U,t)).OK V 16 C := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [layerArgs,get,fst,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
    have hlenS : (run (len (.atom .fst) : Prog false Layer w) V).OK S.len 3 C := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [len,V,Code.run,Atom.run,Bill.one,Bill.word,Bill.pass,Bill.pay,hC]
    have hR (i : ℕ) (hi : i<S.len) : (run (rowArgs.comp FreeRectangleCacheRAM.fragment) (V,i)).OK
        (run FreeRectangleCacheRAM.fragment (atRow F t i,(rin,rout),R)).val (75*(m+1)+320) C := by
      have ha' : (run rowArgs (V,i)).OK (atRow F t i,(rin,rout),R) 16 C := by
        refine ⟨rfl,?_,?_,?_⟩ <;> simp [rowArgs,get,fst,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
      have hfrag := (FreeRectangleCacheRAM.fragment_from_cache (atRow F t i) rin rout R).1
      have hcount := (hF t ht i hi).1
      rw [hcount] at hfrag
      exact (seq ha' (hfrag.mono le_rfl hm)).mono (by omega) le_rfl
    have htab := tabulate (len (.atom .fst)) _ V S.len 3 _ C _ hC hlenS hR
    exact (seq ha htab).mono (by grw [hS]; dsimp [h]; ring_nf; omega) le_rfl
  have hb := tabulate (len (.atom .fst)) _ U F.len 3 _ C _ hlen hL hLayer
  have hflat := TapeConcatRAM.flatten_ok (t:=Fragment) (emitted F rin rout R)
  change (run (TapeConcatRAM.flatten (t:=Fragment)) (emitted F rin rout R)).OK (output F rin rout R)
    (100*((output F rin rout R).len+1)*(F.len+1)) ((output F rin rout R).len+F.len+3) at hflat
  rw [output_len] at hflat
  have hC : count F+F.len+3≤C := by dsimp only [C,cap]; omega
  exact (seq hb (hflat.mono le_rfl hC)).mono (by unfold work h; ring_nf; omega) le_rfl

theorem labels_bound (F : Layers.T) (m W rin rout : ℕ) (R : Ranks.T)
    (hF : ∀ t<F.len, ∀ i<(atLayer F t).len, Fits m W (atRow F t i))
    {i j : ℕ} (hi : i<(output F rin rout R).len) (hj : j<(labels (output F rin rout R) i).len) :
    (labels (output F rin rout R) i).look j 0<W := by
  let X := emitted F rin rout R
  obtain ⟨t,ht,r,hr,he⟩ := TapeConcatRAM.prefix_index Fragment.blank X hi
  have htape : X.look t (Tape.empty _) = Tape.tab (atLayer F t).len (fun i =>
      (run FreeRectangleCacheRAM.fragment (atRow F t i,(rin,rout),R)).val) := by
    simp [X,emitted,Tape.look_tab,ht]
  have he' := TapeConcatRAM.prefix_read Fragment.blank X ht hr
  rw [htape] at hr he'
  change r<(atLayer F t).len at hr
  rw [Tape.look_tab,if_pos hr] at he'
  have hrow : labels (output F rin rout R) i=(atRow F t r).1 := by
    change ((output F rin rout R).look i Fragment.blank).2=_
    rw [output,he,he']
    exact (FreeRectangleCacheRAM.fragment_from_cache (atRow F t r) rin rout R).2
  rw [hrow] at hj ⊢
  exact (hF t ht r hr).2 j hj

end
end AdaptiveDFT.FreePlanFragmentsRAM


