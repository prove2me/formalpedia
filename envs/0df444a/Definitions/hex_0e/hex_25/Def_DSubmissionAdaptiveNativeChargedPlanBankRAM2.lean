-- Prove2me | Definitions.hex_0e.hex_25.Def_DSubmissionAdaptiveNativeChargedPlanBankRAM2
-- name    : DSubmissionAdaptiveNativeChargedPlanBankRAM2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:01:58.482448+00:00
-- url     : https://prove2.me/theorems/0e259cb9-8acc-590b-92ff-f2c9b1ef28f9
-- title:
--   D module Submission.AdaptiveNative.ChargedPlanBankRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_4a.hex_10.Def_DSubmissionAdaptiveNativeChargedPreparedPlanRAM2
import Definitions.hex_ba.hex_59.Def_DSubmissionAdaptiveNativeLinearChargedCoefficientsRAM
import Definitions.hex_2c.hex_c8.Def_DSubmissionAdaptiveNativeRectangleScaleRAM
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Shared preparation of the charged rectangle family

Build each charged member group once. Retain the members for the
destination incidence directory, and carry the same normalization and
layer coefficient into every grade plan for that group.
-/

namespace AdaptiveDFT.ChargedPlanBankRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open Finset
open LinearAuxiliaryMatrixRAM (seq pair tabulate)
open ChargedPreparedPlanRAM (Geometry GeometryInput Ranks prepareWork prepareCap)
open LinearChargedCoefficientsRAM (Weighted Scalars products weighted coeff)
open LinearChargedDescriptorsRAM (Layer members total layer)
noncomputable section

abbrev Parameters := ChargedFrameDirectoryRAM.Parameters
abbrev Piece := p (a w) Geometry
abbrev CachedLayer := p sc (a Piece)
abbrev Cache := a CachedLayer
abbrev Ready := p Parameters (p sc (a Weighted))
abbrev AtLayer := p Ready w
abbrev Group := p Parameters Layer
abbrev AtGroup := p Group w

def fst {s u v : Ty} (c : Prog false s (p u v)) := c.comp (.atom .fst)
def snd {s u v : Ty} (c : Prog false s (p u v)) := c.comp (.atom .snd)
def get {s t : Ty} (c : Prog false s (a t)) (i : Prog false s w) := (c.fork i).comp (.atom .look)
def len {s t : Ty} (c : Prog false s (a t)) := c.comp (.atom .len)
def lit {s : Ty} (n : ℕ) : Prog false s w := .atom (.lit n)
def op {s : Ty} (o : NOp) (c d : Prog false s w) := (c.fork d).comp (.atom (.int o))

def layout : Prog false Parameters (p w w) :=
  (fst (.atom .fst)).fork (op .add (snd (.atom .fst)) (lit 2))
def scaleArgs : Prog false Parameters (p w w) :=
  (op .add (op .mul (fst (.atom .fst)) (snd (.atom .fst))) (lit 2)).fork (snd (.atom .snd))
def metadata : Prog false Parameters (p Scalars (a Weighted)) :=
  layout.comp LinearChargedCoefficientsRAM.prepared
def familyReady : Prog false (p Parameters (p Scalars (a Weighted))) Ready :=
  (Code.atom .fst).fork
    ((((.atom .fst : Prog false (p Parameters (p Scalars (a Weighted))) Parameters).comp scaleArgs).comp
      RectangleScaleRAM.compile).fork (snd (.atom .snd)))

def memberTape : Prog false AtGroup (a w) := snd (get (snd (.atom .fst)) (.atom .snd))
def one : Prog false AtGroup Piece := memberTape.fork
  (((fst (.atom .fst)).fork memberTape).comp ChargedPreparedPlanRAM.prepare)
def group : Prog false Group (a Piece) := .tab (len (.atom .snd)) one
def selectedLayer : Prog false AtLayer Weighted := get (snd (snd (.atom .fst))) (.atom .snd)
def scaled : Prog false AtLayer sc :=
  ((fst (snd (.atom .fst))).fork (fst selectedLayer)).comp (.atom (.scale .scalar))
def oneLayer : Prog false AtLayer CachedLayer := scaled.fork
  (((fst (.atom .fst)).fork (snd selectedLayer)).comp group)
def fromReady : Prog false Ready Cache := .tab (len (snd (.atom .snd))) oneLayer

/-- The retained distance scalars are also used by the free family. -/
def compile : Prog false Parameters (p Scalars Cache) :=
  ((Code.atom .id).fork metadata).comp ((fst (.atom .snd)).fork (familyReady.comp fromReady))

def family (L a m f : ℕ) (ha : Even a) : Cache.T :=
  Tape.tab (L/2+1) fun t =>
    (((2:ℂ)^((L*a+2)*f))⁻¹*coeff L t,
      Tape.tab (total (a+2) L t) fun i =>
        let M := members (a+2) L t i
        (M,ChargedPreparedPlanRAM.geometry L a m f ha M))

def pieceCost (L a m f n : ℕ) :=
  prepareWork L a m f (Tape.tab n fun _ => (0:ℕ))+70

def cost (L a m f : ℕ) :=
  let q := a+2
  400*(L+2)^3+LinearChargedDescriptorsRAM.work q L+150*(L+2)+20*((L*a+2)*f+1)+
    ∑ t ∈ range (L/2+1), (total q L t+1)*(pieceCost L a m f (q^(L-t))+5)+150

def cap (L a m f : ℕ) :=
  let q := a+2
  LinearChargedDescriptorsRAM.cap q L+(L*a+2)*f+(L*a+2)+
    prepareCap L a m f (Tape.tab (q^L) fun _ => (0:ℕ)) + 12

theorem setup_mono (L a m f : ℕ) (M : Tape ℕ) (h : M.len≤(a+2)^L) :
    prepareCap L a m f M ≤ cap L a m f := by
  have h1 : ChargedFrameWordsRAM.cap (a+2) L M ≤
      ChargedFrameWordsRAM.cap (a+2) L (Tape.tab ((a+2)^L) fun _ => 0) := by
    simp [ChargedFrameWordsRAM.cap,h]
  have h2 : ChargedFrameDirectoryRAM.Cap L a M.len m f ≤ ChargedFrameDirectoryRAM.Cap L a ((a+2)^L) m f := by
    unfold ChargedFrameDirectoryRAM.Cap ChargedFrameBanksRAM.CoreCap
    gcongr
  have ho := max_le_max h1 h2
  let B := Tape.tab ((a+2)^L) fun _ => (0:ℕ)
  have hB : prepareCap L a m f M ≤ prepareCap L a m f B :=
    Nat.add_le_add_right (Nat.add_le_add_right ho _) _
  exact hB.trans (by dsimp only [cap,B]; omega)

theorem tabActual {s t : Ty} (n : Prog false s w) (g : Prog false (p s w) t)
    {u : s.T} {N c C : ℕ} (v : ℕ → t.T) (w : ℕ → ℕ) (hn : N≤C)
    (hp : (run n u).OK N c C) (hg : ∀ i<N, (run g (u,i)).OK (v i) (w i) C) :
    (run (.tab n g) u).OK (Tape.tab N v) (c+4+4*N+∑ i ∈ range N,w i) C := by
  have H := (hp.pass (f:=fun l => Bill.tab l t.blank fun i => run g (u,i))
      (Bill.tab_ok w N C t.blank hn hg)).pay (t:=1) (Nat.zero_le C)
  exact H.mono (by simp [sum_add_distrib,sum_const]; omega) le_rfl

theorem compile_ok (L a m f : ℕ) (ha : Even a) :
    (run compile ((L,a),m,f)).OK (products L,family L a m f ha) (cost L a m f) (cap L a m f) := by
  let q := a+2
  let C := cap L a m f
  let n := (L*a+2)*f
  let d : Parameters.T := ((L,a),m,f)
  let norm := (((2:ℂ)^n)⁻¹)
  let A := weighted q L
  let u : Ready.T := (d,norm,A)
  let costs (t : ℕ) := (total q L t+1)*(pieceCost L a m f (q^(L-t))+5)+70
  have hq0 : 0<q := by dsimp only [q]; omega
  have hc : LinearChargedDescriptorsRAM.cap q L≤C := by dsimp only [C,cap,q]; omega
  have hq : q≤C := (by unfold q LinearChargedDescriptorsRAM.cap; omega : q≤LinearChargedDescriptorsRAM.cap q L).trans hc
  have hn : n≤C := by dsimp only [C,cap,n]; omega
  have hd : L*a+2≤C := by dsimp only [C,cap]; omega
  have hsize : L/2+1≤C := (by unfold LinearChargedDescriptorsRAM.cap; omega : L/2+1≤LinearChargedDescriptorsRAM.cap q L).trans hc
  have hbase : (run layout d).OK (L,q) 18 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [layout,op,lit,fst,snd,d,q,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay,hq]
  have hmeta := seq hbase ((LinearChargedCoefficientsRAM.prepared_ok q L hq0).mono le_rfl hc)
  have hstart := pair (f:=(.atom .id : Prog false Parameters Parameters)) (x:=d) (Bill.one_ok d C) hmeta
  have hready : (run familyReady (d,products L,A)).OK u (17*(n+1)+40) C := by
    have hargs : (run ((.atom .fst : Prog false (p Parameters (p Scalars (Ty.a Weighted))) Parameters).comp scaleArgs)
        (d,products L,A)).OK (L*a+2,f) 29 C := by
      refine ⟨rfl,?_,?_,?_⟩ <;>
        simp [scaleArgs,op,fst,snd,lit,d,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay,hd]
    have hN := seq hargs ((RectangleScaleRAM.compile_ok (L*a+2) f).mono le_rfl hn)
    have hA : (run (snd (.atom .snd) : Prog false (p Parameters (p Scalars (Ty.a Weighted))) (Ty.a Weighted))
        (d,products L,A)).OK A 3 C := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
    have hD : (run (.atom .fst : Prog false (p Parameters (p Scalars (Ty.a Weighted))) Parameters)
        (d,products L,A)).OK d 1 C := Bill.one_ok d C
    exact (pair hD (pair hN hA)).mono (by omega) le_rfl
  have hfam (t : ℕ) (ht : t < L/2+1) :
      (run oneLayer (u,t)).OK
        (norm*coeff L t,Tape.tab (total q L t) fun i =>
          let M := members q L t i
          (M,ChargedPreparedPlanRAM.geometry L a m f ha M)) (costs t) C := by
    let E := layer q L t
    have htL : t≤L := by omega
    have hlook : A.look t Weighted.blank=(coeff L t,E) := by simp [A,weighted,Tape.look_tab,ht,E]
    have hscale : (run scaled (u,t)).OK (norm*coeff L t) 24 C := by
      refine ⟨?_,?_,?_,?_⟩ <;>
        simp [scaled,selectedLayer,fst,snd,get,u,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay,hlook]
    have hl : (run ((fst (.atom .fst)).fork (snd selectedLayer)) (u,t)).OK (d,E) 20 C := by
      refine ⟨?_,?_,?_,?_⟩ <;>
        simp [selectedLayer,fst,snd,get,u,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay,hlook]
    have hQ : total q L t≤C := by
      have hm := Nat.mul_le_mul (Nat.choose_le_two_pow L t) (Nat.pow_le_pow_right hq0 htL)
      apply hm.trans
      exact (show 2^L*q^L≤LinearChargedDescriptorsRAM.cap q L by unfold LinearChargedDescriptorsRAM.cap; omega).trans hc
    have hsizeG : (run (len (.atom .snd) : Prog false Group w) (d,E)).OK (total q L t) 3 C := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [len,E,layer,Code.run,Atom.run,Bill.one,Bill.word,Bill.pass,Bill.pay,hQ]
    have hpiece (i : ℕ) (hi : i < total q L t) : (run one ((d,E),i)).OK
        (members q L t i,ChargedPreparedPlanRAM.geometry L a m f ha (members q L t i))
        (pieceCost L a m f (q^(L-t))) C := by
      let M := members q L t i
      have hM : E.look i LinearChargedDescriptorsRAM.Desc.blank=LinearChargedDescriptorsRAM.descriptor q L t i :=
        by simp [E,layer,Tape.look_tab,hi]
      have hwords : (run memberTape ((d,E),i)).OK M 13 C := by
        refine ⟨?_,?_,?_,?_⟩ <;>
          simp [memberTape,snd,get,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay,hM,LinearChargedDescriptorsRAM.descriptor,M]
      have hparams : (run (fst (.atom .fst) : Prog false AtGroup Parameters) ((d,E),i)).OK d 3 C := by
        refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
      have hlen : M.len=q^(L-t) := rfl
      have hc' := setup_mono L a m f M (hlen.trans_le (Nat.pow_le_pow_right hq0 (Nat.sub_le ..)))
      have hp := (ChargedPreparedPlanRAM.prepare_ok L a m f ha M (ChargedFrameWordsRAM.members_bounded a L t i)).mono le_rfl hc'
      exact (pair hwords (seq (pair hparams hwords) hp)).mono
        (by simp only [pieceCost,prepareWork,Tape.len_tab,hlen]; omega) le_rfl
    have H := pair hscale (seq hl (tabulate (len (.atom .snd)) one (d,E) (total q L t) 3 _ C _ hQ hsizeG hpiece))
    exact H.mono (by unfold costs; ring_nf; omega) le_rfl
  have hfa : (run fromReady u).OK (family L a m f ha)
      (7+4+4*(L/2+1)+∑ t ∈ range (L/2+1), costs t) C := by
    have hl : (run (len (snd (.atom .snd)) : Prog false Ready w) u).OK (L/2+1) 7 C := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [u,A,weighted,len,snd,Code.run,Atom.run,Bill.one,Bill.word,Bill.pass,Bill.pay,hsize]
    exact tabActual _ oneLayer _ costs hsize hl hfam
  have hP : (run (fst (.atom .snd) : Prog false (p Parameters (p Scalars (Ty.a Weighted))) Scalars)
      (d,products L,A)).OK (products L) 3 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  exact (seq hstart (pair hP (seq hready hfa))).mono
    (by dsimp only [cost,costs,q,n]; simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_id]; omega) le_rfl

end
end AdaptiveDFT.ChargedPlanBankRAM


