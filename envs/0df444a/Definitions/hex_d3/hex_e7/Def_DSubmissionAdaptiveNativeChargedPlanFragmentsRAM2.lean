-- Prove2me | Definitions.hex_d3.hex_e7.Def_DSubmissionAdaptiveNativeChargedPlanFragmentsRAM2
-- name    : DSubmissionAdaptiveNativeChargedPlanFragmentsRAM2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:03:14.708969+00:00
-- url     : https://prove2.me/theorems/d3e77dcc-fd28-5dc6-9d3f-9b577be2d9bf
-- title:
--   D module Submission.AdaptiveNative.ChargedPlanFragmentsRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_0e.hex_25.Def_DSubmissionAdaptiveNativeChargedPlanBankRAM2
import Definitions.hex_15.hex_00.Def_DSubmissionAdaptiveNativePreparedBoundaryAssemblyRAM
import Definitions.hex_91.hex_60.Def_DSubmissionAdaptiveNativePlannerBlankRAM
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Emit the charged fragments of one directed grade boundary -/

namespace AdaptiveDFT.ChargedPlanFragmentsRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open LinearAuxiliaryMatrixRAM (seq pair tabulate)
open ChargedPlanBankRAM (Cache CachedLayer Piece family)
open PreparedBoundaryAssemblyRAM (Fragment Fragments)
open ChargedPreparedPlanRAM (Geometry Ranks half emitWork emitCap)
open LinearChargedDescriptorsRAM (total members)
noncomputable section

abbrev Grades := p (p w w) Ranks
abbrev Input := p Cache Grades
abbrev Layer := p CachedLayer Grades
abbrev Row := p Layer w

def fst {s u v : Ty} (c : Prog false s (p u v)) := c.comp (.atom .fst)
def snd {s u v : Ty} (c : Prog false s (p u v)) := c.comp (.atom .snd)
def lit {s : Ty} (n : ℕ) : Prog false s w := .atom (.lit n)
def get {s t : Ty} (c : Prog false s (a t)) (i : Prog false s w) := (c.fork i).comp (.atom .look)
def len {s t : Ty} (c : Prog false s (a t)) := c.comp (.atom .len)
def item : Prog false Row Piece := get (snd (fst (.atom .fst))) (.atom .snd)
def args : Prog false Row ChargedPreparedPlanRAM.Stage :=
  (snd item).fork ((fst (snd (.atom .fst))).fork ((fst (fst (.atom .fst))).fork (snd (snd (.atom .fst)))))
def one : Prog false Row Fragment :=
  ((lit 0).fork ((args.comp ChargedPreparedPlanRAM.emit).fork (PlannerBlankRAM.make _))).fork (fst item)
def putLayer : Prog false Layer Fragments := .tab (len (snd (.atom .fst))) one
def layerArgs : Prog false (p Input w) Layer :=
  (get (fst (.atom .fst)) (.atom .snd)).fork (snd (.atom .fst))
def layers : Prog false Input (a Fragments) := .tab (len (.atom .fst)) (layerArgs.comp putLayer)

def compile : Prog false Input Fragments := layers.comp TapeConcatRAM.flatten

def emitted (L a m f B V : ℕ) (ha : Even a) (R : Ranks.T) :=
  Tape.tab (L/2+1) fun t => Tape.tab (total (a+2) L t) fun i =>
    let M := members (a+2) L t i
    let G := ChargedPreparedPlanRAM.geometry L a m f ha M
    let c := (((2:ℂ)^((L*a+2)*f))⁻¹)*LinearChargedCoefficientsRAM.coeff L t
    ((0,ChargedPreparedPlanRAM.plan G B V c R,FreeRectangleBoundaryRAM.Plan.blank),M)

def output (L a m f B V : ℕ) (ha : Even a) (R : Ranks.T) : Fragments.T :=
  TapeConcatRAM.prefixTape Fragment.blank (emitted L a m f B V ha R) (L/2+1)

def count (L a : ℕ) := ∑ t ∈ range (L/2+1), total (a+2) L t

theorem output_len (L a m f B V : ℕ) (ha : Even a) (R : Ranks.T) :
    (output L a m f B V ha R).len=count L a := by
  rw [output,TapeConcatRAM.prefix_len]
  exact sum_congr rfl fun i hi => by simp [emitted,Tape.look_tab,mem_range.mp hi]

theorem labels_bound (L a m f B V : ℕ) (ha : Even a) (R : Ranks.T) {i j : ℕ}
    (hi : i<(output L a m f B V ha R).len)
    (hj : j<(PreparedBoundaryAssemblyRAM.labels (output L a m f B V ha R) i).len) :
    (PreparedBoundaryAssemblyRAM.labels (output L a m f B V ha R) i).look j 0<(a+2)^L := by
  let X := emitted L a m f B V ha R
  obtain ⟨t,ht,r,hr,he⟩ := TapeConcatRAM.prefix_index Fragment.blank X hi
  change t<L/2+1 at ht
  have hx : X.look t (Tape.empty _)=Tape.tab (total (a+2) L t) (fun i =>
      let M := members (a+2) L t i
      let G := ChargedPreparedPlanRAM.geometry L a m f ha M
      let c := (((2:ℂ)^((L*a+2)*f))⁻¹)*LinearChargedCoefficientsRAM.coeff L t
      ((0,ChargedPreparedPlanRAM.plan G B V c R,FreeRectangleBoundaryRAM.Plan.blank),M)) := by
    change (Tape.tab (L/2+1) _).look t _ = _
    rw [Tape.look_tab,if_pos ht]
  have hread := TapeConcatRAM.prefix_read Fragment.blank X ht hr
  rw [hx] at hr hread
  change r<total (a+2) L t at hr
  rw [Tape.look_tab,if_pos hr] at hread
  have hL : PreparedBoundaryAssemblyRAM.labels (output L a m f B V ha R) i=members (a+2) L t r := by
    change ((output L a m f B V ha R).look i Fragment.blank).2=_
    rw [output,he,hread]
  rw [hL] at hj ⊢
  exact ChargedFrameWordsRAM.members_bounded a L t r j hj

def work (L a m : ℕ) := (L+2)*(count L a+1)*(emitWork (half L a m) m+500)
def cap (L a m f : ℕ) := emitCap (half L a m) m f ((a+2)^L)+count L a+L+20

theorem compile_ok (L a m f B V : ℕ) (ha : Even a) (R : Ranks.T) (hm : 0 < m) :
    (run compile (family L a m f ha,(B,V),R)).OK (output L a m f B V ha R)
      (work L a m) (cap L a m f) := by
  let q := a+2
  let H := half L a m
  let C := cap L a m f
  let F := family L a m f ha
  let U : Input.T := (F,(B,V),R)
  let X := emitted L a m f B V ha R
  let NC := count L a
  let base := emitWork H m
  have hCount : NC≤C := by dsimp only [C,cap,NC]; omega
  have hLayers : L/2+1≤C := by dsimp only [C,cap]; omega
  have hEnd : NC+L/2+1+3≤C := by dsimp only [C,cap,NC]; omega
  have hM : m≤H := by unfold H half; omega
  have hPiece (t : ℕ) (ht : t < L/2+1) :
      let T := F.look t CachedLayer.blank
      (run (layerArgs.comp putLayer) (U,t)).OK (X.look t (Tape.empty _)) ((NC+1)*(base+200)) C := by
    intro T
    let E := T.2
    let s := T.1
    have hF : T=( ((2:ℂ)^((L*a+2)*f))⁻¹*LinearChargedCoefficientsRAM.coeff L t,
        Tape.tab (total q L t) fun i => let M := members q L t i; (M,ChargedPreparedPlanRAM.geometry L a m f ha M)) := by
      change (Tape.tab (L/2+1) _).look t CachedLayer.blank = _
      rw [Tape.look_tab,if_pos ht]
    have hE : E.len=total q L t := by unfold E; rw [hF]; rfl
    have hE' : E.len≤NC := by
      rw [hE]; exact single_le_sum (f:=total q L) (fun _ _ => Nat.zero_le _) (mem_range.mpr ht)
    let D : Layer.T := (T,(B,V),R)
    have harg : (run layerArgs (U,t)).OK D 16 C := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [layerArgs,get,fst,snd,U,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
    have hsize : (run (len (snd (.atom .fst)) : Prog false Layer w) D).OK E.len 5 C := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [len,snd,D,Code.run,Atom.run,Bill.one,Bill.word,Bill.pass,Bill.pay]
      exact hE'.trans hCount
    have hrow (i : ℕ) (hi : i<E.len) : (run one (D,i)).OK
        ((X.look t (Tape.empty _)).look i Fragment.blank) (base+160) C := by
      let M := members q L t i
      let G := ChargedPreparedPlanRAM.geometry L a m f ha M
      have hi' : i<total q L t := hi.trans_eq hE
      have hentry : E.look i Piece.blank=(M,G) := by
        unfold E; rw [hF]; change (Tape.tab (total q L t) _).look i Piece.blank=(M,G)
        rw [Tape.look_tab,if_pos hi']
      have he : (run args (D,i)).OK (G,(B,V),s,R) 50 C := by
        refine ⟨?_,?_,?_,?_⟩ <;> simp [args,item,get,fst,snd,D,E,s,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay,hentry]
      have hd : (run (fst item) (D,i)).OK M 20 C := by
        refine ⟨?_,?_,?_,?_⟩ <;> simp [item,get,fst,snd,D,E,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay,hentry]
      have hx : (G.2.1.look 0 (Tape.empty _)).len=M.len :=
        ChargedPreparedPlanRAM.local_labels L a m f ha M B V s R hm
      have hMC : M.len≤q^L := Nat.pow_le_pow_right (by unfold q; omega) (Nat.sub_le ..)
      have hp := ChargedPreparedPlanRAM.emit_ok G B V s R hM
      rw [hx] at hp
      change (run ChargedPreparedPlanRAM.emit (G,(B,V),s,R)).OK
        (ChargedPreparedPlanRAM.plan G B V s R) base (emitCap H m f M.len) at hp
      have hC' : emitCap H m f M.len≤C := by dsimp only [C,cap,H,q] at *; unfold emitCap; omega
      have hb := seq he (hp.mono le_rfl hC')
      have hdummy := (PlannerBlankRAM.make_ok (s:=Row) FreeRectangleBoundaryRAM.Plan (D,i)).mono le_rfl (Nat.zero_le C)
      have hz : (run (lit 0 : Prog false Row w) (D,i)).OK 0 1 C := Bill.word_ok (Nat.zero_le _)
      have ho := pair (pair hz (pair hb hdummy)) hd
      change (run one (D,i)).OK (((emitted L a m f B V ha R).look t (Tape.empty _)).look i Fragment.blank) _ C
      rw [emitted,Tape.look_tab,if_pos ht,Tape.look_tab,if_pos hi']
      have hs : s=(((2:ℂ)^((L*a+2)*f))⁻¹)*LinearChargedCoefficientsRAM.coeff L t := congrArg Prod.fst hF
      rw [←hs]
      exact ho.mono (by change _≤emitWork H m+160; norm_num [PlannerBlankRAM.work,FreeRectangleBoundaryRAM.Plan,
        FreeRectangleBoundaryRAM.EndpointPlan,FreeRectangleBoundaryRAM.MixPlan,FreeRectangleEndpointsRAM.Config]; omega) le_rfl
    have hArray := tabulate _ one D E.len 5 _ C _ (hE'.trans hCount) hsize hrow
    have hEq : Tape.tab E.len (fun i => (X.look t (Tape.empty _)).look i Fragment.blank) = X.look t (Tape.empty _) := by
      have hlen : (X.look t (Tape.empty _)).len=E.len := by simp [X,emitted,Tape.look_tab,ht,hE,q]
      apply Tape.ext_look (by simpa only [Tape.len_tab] using hlen.symm) Fragment.blank
      intro i hi
      change i<E.len at hi
      rw [Tape.look_tab,if_pos hi]
    rw [hEq] at hArray
    exact (seq harg hArray).mono (by grw [hE']; ring_nf; omega) le_rfl
  have hS : (run (len (.atom .fst) : Prog false Input w) U).OK (L/2+1) 3 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [len,U,F,family,Code.run,Atom.run,Bill.one,Bill.word,Bill.pass,Bill.pay,hLayers]
  have hA := tabulate _ (layerArgs.comp putLayer) U (L/2+1) 3 _ C _ hLayers hS hPiece
  have hX : Tape.tab (L/2+1) (fun t => X.look t (Tape.empty _))=X := by
    apply Tape.ext_look (by rfl) (Tape.empty _)
    intro i hi
    change i<L/2+1 at hi
    rw [Tape.look_tab,if_pos hi]
  rw [hX] at hA
  have hflat := TapeConcatRAM.flatten_ok (t:=Fragment) X
  change (run (TapeConcatRAM.flatten (t:=Fragment)) X).OK (output L a m f B V ha R)
    (100*((output L a m f B V ha R).len+1)*(L/2+1+1)) ((output L a m f B V ha R).len+(L/2+1)+3) at hflat
  rw [output_len] at hflat
  refine (seq hA (hflat.mono le_rfl hEnd)).mono ?_ le_rfl
  change _≤(L+2)*(NC+1)*(base+500)
  have hL : L/2+1≤L+1 := by omega
  grw [hL]
  dsimp only [NC,base,H]
  ring_nf
  omega

end
end AdaptiveDFT.ChargedPlanFragmentsRAM


