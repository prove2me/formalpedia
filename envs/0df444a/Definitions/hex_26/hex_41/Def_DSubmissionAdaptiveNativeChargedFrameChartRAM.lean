-- Prove2me | Definitions.hex_26.hex_41.Def_DSubmissionAdaptiveNativeChargedFrameChartRAM
-- name    : DSubmissionAdaptiveNativeChargedFrameChartRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T19:45:10.775339+00:00
-- url     : https://prove2.me/theorems/26413052-e69a-534a-87a7-f3220696d839
-- title:
--   D module Submission.AdaptiveNative.ChargedFrameChartRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_c9.hex_06.Def_DSubmissionAdaptiveNativeChargedFrameSpectatorsRAM
import Definitions.hex_93.hex_15.Def_DSubmissionAdaptiveNativeChargedFrameMasksRAM
import Definitions.hex_c5.hex_c9.Def_DSubmissionAdaptiveNativeChargedRectangleSourceRAM
import Definitions.hex_7f.hex_10.Def_DSubmissionAdaptiveNativeChargedRectangleReadoutRAM
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Physical charged source and destination tables from endpoint letters

The source accumulator gathers from a signed inverse. A single word-pair
scatter transposes the generated forward table to that orientation. The
destination readout directly uses the swapped active map. -/
namespace AdaptiveDFT.ChargedFrameChartRAM
open OAI.PowerSaving hiding Vec
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveLabelFrames AdaptiveProductChart
open ChargedFrameMasksRAM (matrix d coreTable)
open LinearAuxiliaryMatrixRAM (seq pair Vec pack)
open ChargedFrameSpectatorsRAM (Shape Gauge)
open AdaptiveSignedRoutingRAM (bounded injectiveAddress)
open scoped Matrix
noncomputable section

theorem dual_primal {L a : ℕ} (ha : Even a) (v : Anchors L a) :
    (matrix ha v true)ᵀ * matrix ha v false=1 := by
  ext i j
  let e := AdaptiveLabelFrames.RAM.layout L a
  have h := frame_columns ha v (e i) (e j)
  unfold dot at h
  rw [←e.sum_comp] at h
  rw [Matrix.mul_apply,Matrix.one_apply]
  simp only [e.injective.eq_iff] at h
  calc
    _ = ∑ k, gram (dual ha (label v) (unit (e i))) (e k) * primal (label v) (gram (label v)) (unit (e j)) (e k) := by
      apply sum_congr rfl
      intro k _
      rfl
    _ = _ := h

theorem matrix_injective {L a : ℕ} (ha : Even a) (v : Anchors L a) (r : Bool) : Function.Injective (matrix ha v r).mulVec := by
  have h := congrArg Matrix.det (dual_primal ha v)
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at h
  apply Matrix.mulVec_injective_of_det_ne_zero
  cases r
  · intro hz; rw [hz,mul_zero] at h; exact zero_ne_one h
  · intro hz; rw [hz,zero_mul] at h; exact zero_ne_one h

def shape {L a : ℕ} (lowBits highBits : ℕ) (_v : Anchors L a) : Shape :=
  ⟨lowBits,highBits,L*a+1⟩
theorem radix_eq {L a : ℕ} (lo hi : ℕ) (v : Anchors L a) : (shape lo hi v).H=2^(d L a) := by
  simp [shape,Shape.H,Shape.T,d,pow_succ,mul_comm]
theorem core_length {L a : ℕ} (ha : Even a) (v : Anchors L a) (lo hi : ℕ) :
    (coreTable ha v).len=(shape lo hi v).H*(shape lo hi v).H := by
  simp [coreTable,LinearAuxiliaryEndpointRAM.table,AdaptiveSignedRoutingRAM.liftColumns_len,LinearAuxiliaryEndpointRAM.digits,radix_eq]
theorem core_bounded {L a : ℕ} (ha : Even a) (v : Anchors L a) : bounded (coreTable ha v) :=
  LinearAuxiliaryEndpointRAM.table_bounded true 0 1 _ _
theorem core_injective {L a : ℕ} (ha : Even a) (v : Anchors L a) : injectiveAddress (coreTable ha v) :=
  LinearAuxiliaryEndpointRAM.table_injective true 0 1 _ _ (matrix_injective ha v false) (matrix_injective ha v true)

def forward {L a : ℕ} (ha : Even a) (v : Anchors L a) (lo hi f : ℕ) (dst : Bool) :=
  ChargedFrameSpectatorsRAM.table (shape lo hi v) (coreTable ha v) dst f
theorem forward_length {L a : ℕ} (ha : Even a) (v : Anchors L a) (lo hi f : ℕ) (dst : Bool) :
    (forward ha v lo hi f dst).len=(shape lo hi v).V^f := AdaptiveSignedRoutingRAM.liftColumns_len _ _
theorem forward_bounded {L a : ℕ} (ha : Even a) (v : Anchors L a) (lo hi f : ℕ) (dst : Bool) :
    bounded (forward ha v lo hi f dst) :=
  AdaptiveSignedRoutingRAM.liftColumns_bounded _ (by change 0<(shape lo hi v).B*(shape lo hi v).B; unfold Shape.B Shape.J Shape.K Shape.T; positivity)
    (ChargedFrameSpectatorsRAM.digits_bounded _ _ _ (core_length _ _ _ _) (core_bounded _ _)) _
theorem forward_injective {L a : ℕ} (ha : Even a) (v : Anchors L a) (lo hi f : ℕ) (dst : Bool) :
    injectiveAddress (forward ha v lo hi f dst) :=
  ChargedFrameSpectatorsRAM.table_injective _ _ _ _ (core_length _ _ _ _) (core_bounded _ _) (core_injective _ _)

def fst {s u v : Ty} (f : Prog false s (p u v)) := f.comp (.atom .fst)
def snd {s u v : Ty} (f : Prog false s (p u v)) := f.comp (.atom .snd)
def get {s u : Ty} (f : Prog false s (Ty.a u)) (i : Prog false s w) := (f.fork i).comp (.atom .look)

def inverseRow : Prog false (p Gauge w) (p w (p w w)) :=
  let e := get (.atom .fst) (.atom .snd)
  (fst e).fork ((Code.atom .snd).fork (snd e))
def invert : Prog false Gauge Gauge := .sow (.atom .len) (.atom .len) inverseRow
def inverse (G : Tape (ℕ×ℕ)) := Tape.sow G.len G.len (0,0) fun i =>
  let e := G.look i (0,0)
  (e.1,i,e.2)
theorem invert_ok (G : Tape (ℕ×ℕ)) : (run invert G).OK (inverse G) (50*(G.len+1)) G.len := by
  let f (i : ℕ) := let e := G.look i (0,0); (e.1,i,e.2)
  have hr (i : ℕ) (_ : i<G.len) : (run inverseRow (G,i)).OK (f i) 40 G.len := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [inverseRow,get,fst,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hs := Bill.native_sow_ok (fun _ => 40) G.len G.len G.len (0,0) le_rfl le_rfl hr
  have hl : (run (.atom .len : Prog false Gauge w) G).OK G.len 1 G.len := Bill.word_ok le_rfl
  exact ((hl.pass (f:=fun n => (run (.atom .len : Prog false Gauge w) G).pass
    (fun k => Bill.sow n k (0,0) (fun i => run inverseRow (G,i)))) (hl.pass hs)).pay (t:=1) (Nat.zero_le _)).mono (by simp; omega) le_rfl

theorem inverse_at (G : Tape (ℕ×ℕ)) (hb : bounded G) (hinj : injectiveAddress G) (i : ℕ) (hi : i<G.len) :
    (inverse G).look (G.look i (0,0)).1 (0,0)=(i,(G.look i (0,0)).2) := by
  exact Tape.sow_look_written ((hb i hi).1) hi rfl (fun j hj hlen he => (Nat.ne_of_gt hj) (hinj j hlen i hi he))

abbrev Input := p (p ChargedFrameSpectatorsRAM.Dims w) Preparation.Input
def call : Prog false Input ChargedFrameSpectatorsRAM.Input :=
  let g := fst (.atom .fst)
  let active := ((Code.atom .snd).fork (fst (snd g))).comp ChargedFrameMasksRAM.core
  (g.fork active).fork (snd (.atom .fst))
def compile (dst : Bool) : Prog false Input Gauge :=
  let generated := call.comp (ChargedFrameSpectatorsRAM.compile dst)
  if dst then generated else generated.comp invert
def chart {L a : ℕ} (ha : Even a) (v : Anchors L a) (lo hi f : ℕ) (dst : Bool) :=
  let F := forward ha v lo hi f dst
  if dst then F else inverse F
def Work {L a : ℕ} (v : Anchors L a) (lo hi f : ℕ) :=
  let V := (shape lo hi v).V
  ChargedFrameMasksRAM.Work L a + LinearAuxiliaryEndpointRAM.Work 0 (d L a) 1+900*(V+1)+650*(V^f+1)+60
def Cap {L a : ℕ} (v : Anchors L a) (lo hi f : ℕ) :=
  let V := (shape lo hi v).V
  max (max (ChargedFrameMasksRAM.Cap L a) (LinearAuxiliaryEndpointRAM.Cap 0 (d L a) 1)) (V+V^f+8)
theorem compile_ok {L a : ℕ} (ha : Even a) (v : Anchors L a) (lo hi f : ℕ) (dst : Bool) :
    (run (compile dst) (((shape lo hi v).words,f),a,Preparation.letters v)).OK
      (chart ha v lo hi f dst) (Work v lo hi f) (Cap v lo hi f) := by
  let s := shape lo hi v
  let u : Input.T := ((s.words,f),a,Preparation.letters v)
  let P := Cap v lo hi f
  have hcore := (ChargedFrameMasksRAM.core_ok ha v).mono le_rfl (show _≤P from Nat.le_max_left _ _)
  have harg : (run ((Code.atom .snd).fork (fst (snd (fst (.atom .fst)))) : Prog false Input ChargedFrameMasksRAM.ActiveInput) u).OK
      ((a,Preparation.letters v),2^(d L a)) 12 P := by
    rw [←radix_eq lo hi v]
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hg : (run (fst (.atom .fst) : Prog false Input ChargedFrameSpectatorsRAM.Dims) u).OK s.words 3 P := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hf : (run (snd (.atom .fst) : Prog false Input w) u).OK f 3 P := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hcall := pair (pair hg (seq harg hcore)) hf
  have hgen := seq hcall ((ChargedFrameSpectatorsRAM.compile_ok s _ dst f (core_length ha v lo hi) (core_bounded ha v)).mono
    le_rfl (show _≤P from Nat.le_max_right _ _))
  have hcap : s.V^f≤P := Nat.le_trans (by omega : s.V^f ≤ s.V+s.V^f+8) (Nat.le_max_right _ _)
  cases dst with
  | true => exact hgen.mono (by dsimp [Work,s]; omega) le_rfl
  | false =>
    have hu := invert_ok (forward ha v lo hi f false)
    rw [forward_length] at hu
    exact (seq hgen (hu.mono le_rfl hcap)).mono (by dsimp [Work,s]; omega) le_rfl

/-- The charged source gather evaluates to the signed source value at the
forward image of every physical address. -/
theorem source_at {L a : ℕ} (ha : Even a) (v : Anchors L a) (lo hi f label k : ℕ)
    (U : MiddleGradeInjectionRAM.Data) (i : ℕ) (hi' : i<(forward ha v lo hi f false).len) :
    let F := forward ha v lo hi f false
    ChargedRectangleSourceRAM.term (label,chart ha v lo hi f false) U k (F.look i (0,0)).1 =
      FreeRectangleEndpointsRAM.signed (F.look i (0,0)).2 (((U.look label (Tape.empty _)).look (k-1) (Tape.empty _)).look i 0) := by
  intro F
  let addr := (F.look i (0,0)).1
  change FreeRectangleEndpointsRAM.signed ((inverse F).look addr (0,0)).2 (((U.look label (Tape.empty _)).look (k-1) (Tape.empty _)).look ((inverse F).look addr (0,0)).1 0)=_
  dsimp only [addr]
  rw [inverse_at F (forward_bounded _ _ _ _ _ _) (forward_injective _ _ _ _ _ _) i hi']

theorem lift_one (G : Tape (ℕ×ℕ)) (hg : bounded G) : AdaptiveSignedRoutingRAM.liftColumns G 1=G := by
  apply Tape.ext_look (by rw [AdaptiveSignedRoutingRAM.liftColumns_len,pow_one]) (0,0)
  intro i hi
  have hl : i<G.len := by simpa only [AdaptiveSignedRoutingRAM.liftColumns_len,pow_one] using hi
  have hsign : (G.pos ⟨i,hl⟩).2<2 := by simpa [Tape.look,hl] using (hg _ hl).2
  simp [AdaptiveSignedRoutingRAM.liftColumns,AdaptiveSignedRoutingRAM.liftSpec,Tape.look_tab,hl,Nat.mod_eq_of_lt hsign]

/-- One packed active digit contains the primal matrix image, the Gram-dual
matrix image, and the parity of the two original active words. -/
theorem core_at {L a : ℕ} (ha : Even a) (v : Anchors L a) (x y : Vec (d L a)) :
    let H := 2^(d L a)
    (coreTable ha v).look (LinearPhysicalRouteRAM.join H (pack x) (pack y)) (0,0) =
      (LinearPhysicalRouteRAM.join H (pack ((matrix ha v false).mulVec x)) (pack ((matrix ha v true).mulVec y)),
        MiddleGaugeTableRAM.parity (pack x) (pack y)) := by
  intro H
  rw [coreTable,LinearAuxiliaryEndpointRAM.table,lift_one _ (LinearAuxiliaryEndpointRAM.digits_bounded _ _ _ _)]
  simpa [H,LinearPhysicalRouteRAM.join] using LinearAuxiliaryEndpointRAM.digit_at true 0 (matrix ha v false) (matrix ha v true) x y 0 0 (by decide) (by decide)

/-- The physical charged digit has the router's two active frame images, retains
both spectator words and uses the common active chirp in either direction. -/
theorem digit_at {L a : ℕ} (ha : Even a) (v : Anchors L a) (lo hi : ℕ) (dst : Bool) (x y : Vec (d L a)) (g h : ℕ) :
    let s := shape lo hi v
    g<s.J*s.K → h<s.J*s.K →
    let i := LinearPhysicalRouteRAM.join s.B (LinearPhysicalRouteRAM.place s.J s.K (pack x) g) (LinearPhysicalRouteRAM.place s.J s.K (pack y) h)
    let a := pack ((matrix ha v false).mulVec x)
    let b := pack ((matrix ha v true).mulVec y)
    ChargedFrameSpectatorsRAM.digit s (coreTable ha v) dst i =
      (LinearPhysicalRouteRAM.join s.B (LinearPhysicalRouteRAM.place s.J s.K (if dst then b else a) g)
        (LinearPhysicalRouteRAM.place s.J s.K (if dst then a else b) h),MiddleGaugeTableRAM.parity (pack x) (pack y)) := by
  intro s hg hh i A B
  have hH := radix_eq lo hi v
  have hx : pack x<s.H := hH ▸ LinearAuxiliaryMatrixRAM.pack_bound x
  have ha' : A<s.H := hH ▸ LinearAuxiliaryMatrixRAM.pack_bound _
  have hcore := core_at ha v x y
  change (coreTable ha v).look (LinearPhysicalRouteRAM.join (2^(d L a)) (pack x) (pack y)) (0,0)=_ at hcore
  rw [←hH] at hcore
  have he := ChargedFrameSpectatorsRAM.digit_at s (coreTable ha v) dst (pack x) (pack y) g h hx hg hh
  dsimp only at he
  rw [hcore] at he
  have hlow : LinearPhysicalRouteRAM.join s.H A B%s.H=A := by simp [LinearPhysicalRouteRAM.join,Nat.mod_eq_of_lt ha']
  have hhigh : LinearPhysicalRouteRAM.join s.H A B/s.H=B := by
    simp [LinearPhysicalRouteRAM.join,Nat.add_mul_div_left _ _ (by omega : 0<s.H),Nat.div_eq_of_lt ha']
  change ChargedFrameSpectatorsRAM.digit s (coreTable ha v) dst i = (LinearPhysicalRouteRAM.join s.B (ChargedFrameSpectatorsRAM.placed s false dst (LinearPhysicalRouteRAM.join s.H A B) g) (ChargedFrameSpectatorsRAM.placed s true dst (LinearPhysicalRouteRAM.join s.H A B) h),_) at he
  cases dst <;> simpa [ChargedFrameSpectatorsRAM.placed,hlow,hhigh] using he

/-- Destination gathers the signed value of the active-swapped image. -/
theorem destination_at {L a : ℕ} (ha : Even a) (v : Anchors L a) (lo hi f : ℕ)
    (M : ChargedRectangleReadoutRAM.MapBank) (X : MiddleGradeInjectionRAM.Data) (l r i j : ℕ)
    (ht : ChargedRectangleReadoutRAM.chart M j l=chart ha v lo hi f true) :
    let e := (forward ha v lo hi f true).look i (0,0)
    ChargedRectangleReadoutRAM.term M X l r i j =
      FreeRectangleEndpointsRAM.signed e.2 ((ChargedRectangleReadoutRAM.queryRow X j r).look e.1 0) := by
  unfold ChargedRectangleReadoutRAM.term
  rw [ht]
  rfl

end
end AdaptiveDFT.ChargedFrameChartRAM


