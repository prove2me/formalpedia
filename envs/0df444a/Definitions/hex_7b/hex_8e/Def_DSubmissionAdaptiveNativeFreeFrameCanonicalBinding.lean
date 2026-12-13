-- Prove2me | Definitions.hex_7b.hex_8e.Def_DSubmissionAdaptiveNativeFreeFrameCanonicalBinding
-- name    : DSubmissionAdaptiveNativeFreeFrameCanonicalBinding
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T22:10:00.13782+00:00
-- url     : https://prove2.me/theorems/7b8e88b3-5bfb-5bb6-b459-d8722b5e9396
-- title:
--   D module Submission.AdaptiveNative.FreeFrameCanonicalBinding
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_b6.hex_25.Def_DSubmissionAdaptiveNativeFreeFramePhysicalEntry
import Definitions.hex_ca.hex_23.Def_DSubmissionAdaptiveNativeLinearFreePrefixGeometry

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # One common chart for the actual numbered free endpoint plans

The source numbers the target-span directions first. The destination
numbers the same basis after the cyclic shift by that prefix length, and
uses its physical Gram-dual chart. -/
namespace AdaptiveDFT.FreeFrameCanonicalBinding
open OAI.PowerSaving OAI.PowerSaving.Binary
open AdaptiveProductChart (Anchors Tag)
open AdaptiveLabelFrames (Bit label gram unit)
open LinearFreeEndpointBanksRAM (Endpoint height Orthogonal numberedEndpoint)
open LinearFreeChartNumbering (Proper cut basisOrder anchor points)
open LinearFreeProjectionRAM (Words)
open LinearAuxiliaryNativeRAM (width)
open FreeFrameCompiledKernel (Geometry pull flat ordering)
open FreeFramePhysicalKernel (Coord)
open FreeFrameEndpointEntry (slots)
open FreeFramePackedAlign (Head Tail)
noncomputable section
variable {L a : ℕ}

abbrev ht (L a : ℕ) (T : Words.T) (dst : Bool) := height (L:=L) (a:=a) T dst
abbrev Side (L a : ℕ) (T : Words.T) (dst : Bool) := Fin (ht L a T dst)
theorem split_dim (ha : Even a) (T : Words.T) (hp : Proper L (a+2) T) (dst : Bool) :
    ht L a T dst+ht L a T (!dst)=width L a+1 := by
  have hc := (cut (L:=L) (a:=a) T).isLt
  have hd := LinearFreeChartNumbering.dimension T hp ha
  cases dst <;> simp only [ht,height,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true] <;> omega

def number (ha : Even a) (T : Words.T) (hp : Proper L (a+2) T) (dst : Bool) :
    Side L a T dst ⊕ Side L a T (!dst) ≃ Fin (width L a+1) :=
  finSumFinEquiv.trans (finCongr (split_dim ha T hp dst))

def tags (ha : Even a) (T : Words.T) (hp : Proper L (a+2) T) :=
  (number ha T hp false).trans (basisOrder T hp ha false)

def shift (ha : Even a) (T : Words.T) (hp : Proper L (a+2) T) (i : Fin (width L a+1)) :=
  let e := finCongr (LinearFreeChartNumbering.dimension T hp ha)
  e (e.symm i+cut (L:=L) (a:=a) T)
theorem rotated_tag (ha : Even a) (T : Words.T) (hp : Proper L (a+2) T) (i : Fin (width L a+1)) :
    basisOrder T hp ha true i=basisOrder T hp ha false (shift ha T hp i) := by
  rfl

/-- The actual destination's numbered directions are the source directions
with their two contiguous blocks exchanged, in identical internal order. -/
theorem numbered_swap (ha : Even a) (T : Words.T) (hp : Proper L (a+2) T)
    (u : Side L a T true ⊕ Side L a T false) :
    basisOrder T hp ha true (number ha T hp true u)=tags ha T hp (Sum.swap u) := by
  rw [rotated_tag]
  apply (basisOrder T hp ha false).congr_arg
  apply Fin.ext
  let c := (cut (L:=L) (a:=a) T).val
  let d := (points L a T).length+2
  have hd : d=width L a+1 := LinearFreeChartNumbering.dimension T hp ha
  have hc : c<d := (cut (L:=L) (a:=a) T).isLt
  rcases u with u|u
  · change (u.val+c)%d=c+u.val
    have hu : u.val<width L a+1-c := u.isLt
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · change ((width L a+1-c+u.val)+c)%d=u.val
    have hu : u.val<c := u.isLt
    rw [show width L a+1-c+u.val+c=d+u.val by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]

def canonical (ha : Even a) (T : Words.T) (hp : Proper L (a+2) T) :
    Coord (Side L a T false) (Side L a T true) L a :=
  (pull (tags ha T hp)).symm.trans
    (AdaptiveProductChart.chart ha (anchor L a T false) (anchor L a T true) (LinearFreeChartNumbering.anchor_ne T hp)).symm

theorem canonical_column (ha : Even a) (T : Words.T) (hp : Proper L (a+2) T) (u) :
    canonical ha T hp (unit u)=AdaptiveProductChart.physicalColumn _ _ (tags ha T hp u) := by
  change AdaptiveProductChart.vector _ _ (fun t => unit u ((tags ha T hp).symm t))=AdaptiveProductChart.vector _ _ _
  congr 1; funext t
  change (if (tags ha T hp).symm t=u then 1 else 0)=(if t=(tags ha T hp) u then 1 else 0)
  simp only [Equiv.symm_apply_eq]

abbrev oriented (ha : Even a) (T : Words.T) (hp : Proper L (a+2) T) (dst : Bool) :
    Coord (Side L a T dst) (Side L a T (!dst)) L a :=
  match dst with
  | false => canonical ha T hp
  | true => FreeFrameKernel.rotatedDual ha (canonical ha T hp)

variable (ha : Even a) (T : Words.T) (hp : Proper L (a+2) T) (dst : Bool) (v : Anchors L a)
variable (ho : Orthogonal ha T hp dst v)
abbrev endpt := numberedEndpoint ha T hp dst v ho
abbrev plan := slots (endpt ha T hp dst v ho)
abbrev layout := (plan ha T hp dst v ho).layout v (endpt ha T hp dst v ho).h (endpt ha T hp dst v ho).pivot
def front : Side L a T dst ≃ Head (layout ha T hp dst v ho) := finCongr rfl

theorem back_dim : ht L a T (!dst)=(layout ha T hp dst v ho).r+(layout ha T hp dst v ho).tailBits+1 := by
  have h := (plan ha T hp dst v ho).dimension (endpt ha T hp dst v ho).first
  have hd := split_dim ha T hp dst
  have hh : (layout ha T hp dst v ho).h=ht L a T dst := rfl
  change (layout ha T hp dst v ho).h+(layout ha T hp dst v ho).r+(layout ha T hp dst v ho).tailBits=width L a at h
  omega
def back : Side L a T (!dst) ≃ Tail (layout ha T hp dst v ho) := finCongr (back_dim ha T hp dst v ho)

def physicalOrder :=
  (ordering (layout ha T hp dst v ho) (front ha T hp dst v ho) (back ha T hp dst v ho)).trans
    (finCongr (congrArg Nat.succ ((plan ha T hp dst v ho).dimension (endpt ha T hp dst v ho).first)))

theorem order_eq : physicalOrder ha T hp dst v ho=number ha T hp dst := by
  ext i
  rcases i with u|u <;> rfl

theorem paired_chart :
    (pull (finCongr (congrArg Nat.succ ((plan ha T hp dst v ho).dimension (endpt ha T hp dst v ho).first)))).trans
      (flat (oriented ha T hp dst) (layout ha T hp dst v ho) (front ha T hp dst v ho) (back ha T hp dst v ho))=(plan ha T hp dst v ho).chart ha := by
  let F := front ha T hp dst v ho
  let B := back ha T hp dst v ho
  let I := physicalOrder ha T hp dst v ho
  let C := oriented ha T hp dst
  let U := (plan ha T hp dst v ho).chart ha
  let R := (pull (finCongr (congrArg Nat.succ ((plan ha T hp dst v ho).dimension (endpt ha T hp dst v ho).first)))).trans (flat C (layout ha T hp dst v ho) F B)
  have inv (z : AdaptiveProductChart.Ambient L a) (u) : R.symm z (I u)=C.symm z u :=
    congrArg (C.symm z) (I.symm_apply_apply u)
  suffices read : ∀ z (u), U.symm z (I u)=C.symm z u by
    change R=U
    ext w : 1
    apply U.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    calc U.symm (R w)=R.symm (R w) := by
           funext i; obtain ⟨u,rfl⟩ := I.surjective i
           exact (read (R w) u).trans (inv (R w) u).symm
         _=w := R.symm_apply_apply w
  intro z u
  have hi : I u=number ha T hp dst u := congrArg (fun e => e u) (order_eq ha T hp dst v ho)
  rw [hi]
  cases dst with
  | false =>
    rfl
  | true =>
    let A := anchor L a T false
    let o := anchor L a T true
    let e := basisOrder T hp ha true
    let D := LinearCanonicalLabelRAM.numberedChart ha A o (LinearFreeChartNumbering.anchor_ne T hp) e
    change (LinearAdaptedPivot.dualChart D ha).symm z (number ha T hp true u)=
      (LinearAdaptedPivot.dualChart (canonical ha T hp) ha).symm z (Sum.swap u)
    rw [LinearAdaptedPivot.dualChart_coordinates,LinearAdaptedPivot.dualChart_coordinates,canonical_column,
      LinearCanonicalLabelRAM.numbered_column,numbered_swap]

def geometry : Geometry (oriented ha T hp dst) v :=
  (plan ha T hp dst v ho).geometry ha v (oriented ha T hp dst) (endpt ha T hp dst v ho).h (endpt ha T hp dst v ho).pivot (endpt ha T hp dst v ho).first (front ha T hp dst v ho) (back ha T hp dst v ho)
    (paired_chart ha T hp dst v ho) ho

theorem auxiliary (m f : ℕ) :
    (FreeFrameEndpointEntry.chart (geometry ha T hp dst v ho) ha m f).tape=(endpt ha T hp dst v ho).auxiliary ha m f :=
  FreeFrameEndpointEntry.emitted (endpt ha T hp dst v ho) ha (oriented ha T hp dst) _ _ (paired_chart ha T hp dst v ho) ho

theorem valid : (geometry ha T hp dst v ho).layout.Valid := (plan ha T hp dst v ho).valid (endpt ha T hp dst v ho).first

theorem alignment {m : ℕ} (j : Fin m) (f : ℕ) :
    (FreeFrameMatchedEntry.route (geometry ha T hp dst v ho) j dst (valid ha T hp dst v ho) f).tape=((endpt ha T hp dst v ho).shape m j).table f := rfl

theorem compatible {m : ℕ} (j : Fin m) (v w : Anchors L a)
    (hv : Orthogonal ha T hp false v) (hw : Orthogonal ha T hp true w) :
    let s := geometry ha T hp false v hv
    let t := geometry ha T hp true w hw
    FreeFrameCommonAddress.Compatible (FreeFrameFrequencyRoute.shape s j false) (FreeFrameFrequencyRoute.shape t j true)
      s.front s.back t.front t.back := ⟨fun _ => rfl,fun _ => rfl⟩

end
end AdaptiveDFT.FreeFrameCanonicalBinding


