-- Prove2me | Definitions.hex_cb.hex_41.Def_DSubmissionAdaptiveNativeFreeFrameEndpointEntry
-- name    : DSubmissionAdaptiveNativeFreeFrameEndpointEntry
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T22:01:45.340128+00:00
-- url     : https://prove2.me/theorems/cb419c73-7132-5e34-b2e1-60eb3c5146ca
-- title:
--   D module Submission.AdaptiveNative.FreeFrameEndpointEntry
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_2c.hex_b8.Def_DSubmissionAdaptiveNativeFreeFrameAuxiliaryCode
import Definitions.hex_a6.hex_3c.Def_DSubmissionAdaptiveNativeLinearAuxiliaryChartBijection

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Free rectangle endpoint entries on the actual scheduler words -/
namespace AdaptiveDFT.FreeFrameEndpointEntry
open OAI.PowerSaving OAI.PowerSaving.Binary Finset
open AdaptiveLabelFrames (Bit label gram unit)
open AdaptiveProductChart (Anchors)
open PairedWalshProduct (Address PackedHalf selectPaired)
open ChargedFrameKernel (aux)
open FreeFrameAuxiliaryCode (preword matrix chirp bitsWidth)
open FreeFrameCompiledKernel (Geometry)
open FreeFramePhysicalKernel (Coord)
open FreeFrameWalshAxes (Word)
open ChargedBundleSemantics (Chart code wordAt)
noncomputable section
variable {L a m f : ℕ} {H K : Type*}

def resize {n k : ℕ} (e : n=k) : Bits n ≃ Bits k := (finCongr e).arrowCongr (Equiv.refl F)
theorem resize_loc {n k : ℕ} (e : n=k) (x : Bits n) : (bits k).loc (resize e x)=(bits n).loc x := by subst k; rfl
theorem resized_entry {n k : ℕ} (e : n=k) (p : ℕ → Bool) (y x : Bits n) :
    BundleFiberSemantics.entry p (resize e y) (resize e x)=BundleFiberSemantics.entry p y x := by subst k; rfl

def original (m n f : ℕ) : Address (PackedHalf m n f) ≃ Bits (f*(2*(m+n))) :=
  (PackedWalshGauge.axes m n f).trans (resize (mul_comm ..))

theorem axesWidth {C : Coord H K L a} {S : Anchors L a} (g : Geometry C S) (m f : ℕ) :
    2*(m+(g.layout.h+(g.layout.r+g.layout.tailBits)))*f = f*(2*(m+aux L a)) := by rw [bitsWidth]; ring

def packed {C : Coord H K L a} {S : Anchors L a} (g : Geometry C S) (m f : ℕ) :=
  (PackedWalshGauge.reaxis (m+(g.layout.h+(g.layout.r+g.layout.tailBits))) f).trans (resize (axesWidth g m f))

def chart {C : Coord H K L a} {S : Anchors L a} (g : Geometry C S) (ha : Even a) (m f : ℕ) :
    Chart (f*(2*(m+aux L a))) where
  tape := LinearAuxiliaryEndpointRAM.table true m f (matrix g ha false) (matrix g ha true)
  length := by
    rw [LinearAuxiliaryEndpointRAM.table,AdaptiveSignedRoutingRAM.liftColumns_len]
    change ((2^m*2^(aux L a))*(2^m*2^(aux L a)))^f=_
    rw [←pow_add,←pow_add,←pow_mul]
    congr 1; ring
  bounded := LinearAuxiliaryEndpointRAM.table_bounded true m f _ _
  injective := by
    let t := FreeFramePackedIngress.pivot g.layout
    have eq : g.nativeChart.symm (label S) (g.position t)=g.numbered.symm (label S) t := by
      change g.numbered.symm (label S) (g.position.symm (g.position t))=_
      rw [Equiv.symm_apply_apply]
    exact LinearAuxiliaryChartBijection.table_injective ha S g.nativeChart (g.position t) (eq.trans g.selected) false m f

theorem original_loc (x : Address (PackedHalf m n f)) :
    (bits _).loc (original m n f x)=(PackedWalshGauge.address m n f x).val := resize_loc (mul_comm ..) (PackedWalshGauge.axes m n f x)
theorem packed_loc {C : Coord H K L a} {S : Anchors L a} (g : Geometry C S) (m f : ℕ) (Y) :
    (bits _).loc (packed g m f Y)=PackedWalshGauge.location _ f Y := resize_loc (axesWidth g m f) (PackedWalshGauge.reaxis _ f Y)

theorem chart_word {C : Coord H K L a} {S : Anchors L a} (g : Geometry C S) (ha : Even a) (j : Fin m)
    (x : Address (PackedHalf m (aux L a) f)) :
    wordAt (chart g ha m f) (original m (aux L a) f x)=packed g m f (preword g ha j x) := by
  apply (bits _).inj
  rw [ChargedBundleSemantics.wordAt_loc,packed_loc,code,original_loc]
  exact (FreeFrameAuxiliaryCode.geometry_read g ha j x).1

theorem chart_sign {C : Coord H K L a} {S : Anchors L a} (g : Geometry C S) (ha : Even a)
    (x : Address (PackedHalf m (aux L a) f)) :
    FreeRectangleEndpointsRAM.signed (code (chart g ha m f) (original m (aux L a) f x)).2 1=sign (chirp x) := by
  let D := chart g ha m f
  let z := code D (original m (aux L a) f x)
  have hn : z.2<2 := (D.bounded _ (((bits _).bd _).trans_eq D.length.symm)).2
  have h : (z.2:Bit)=chirp x := by
    dsimp only [z,D,code]
    rw [original_loc]
    exact (FreeFrameAuxiliaryCode.table_read (matrix g ha false) (matrix g ha true) x).2
  rw [←h]
  change FreeRectangleEndpointsRAM.signed z.2 1=sign (z.2:Bit)
  generalize z.2=k at *
  interval_cases k <;> simp [FreeRectangleEndpointsRAM.signed,sign]

theorem symmetric (p : ℕ → Bool) {n : ℕ} (x y : Bits n) :
    BundleFiberSemantics.entry p x y=BundleFiberSemantics.entry p y x := by
  unfold BundleFiberSemantics.entry
  congr 1
  · apply propext; constructor <;> intro h j hj <;> exact (h j hj).symm
  · simp_rw [mul_comm]

/-- The coefficients of both expanded runtime endpoints at any candidate
post-Walsh word use exactly the auxiliary chirp and the physical child entry. -/
theorem entries {C : Coord H K L a} {S : Anchors L a} (g : Geometry C S) (ha : Even a) (j : Fin m)
    (x : Address (PackedHalf m (aux L a) f)) (Y) :
    let X := original m (aux L a) f x
    let A := chart g ha m f
    let y := packed g m f Y
    let N := m+(g.layout.h+(g.layout.r+g.layout.tailBits))
    let W := BundleFiberSemantics.entry (FreeBundleSemantics.pick N m g.layout.h)
      (PackedWalshGauge.reaxis N f Y) (PackedWalshGauge.reaxis N f (preword g ha j x))
    FreeBundleSemantics.sourceEntry (H:=m+aux L a) (m:=m) (h:=g.layout.h) A y X = sign (chirp x)*W ∧
    FreeBundleSemantics.targetEntry (H:=m+aux L a) (m:=m) (h:=g.layout.h) A X y = sign (chirp x)*W := by
  dsimp only
  unfold FreeBundleSemantics.sourceEntry FreeBundleSemantics.targetEntry
  rw [chart_word g ha j,chart_sign]
  rw [symmetric _ (packed g m f (preword g ha j x)) (packed g m f Y)]
  have ep := resized_entry (axesWidth g m f) (FreeBundleSemantics.pick (m+aux L a) m g.layout.h)
    (PackedWalshGauge.reaxis _ f Y) (PackedWalshGauge.reaxis _ f (preword g ha j x))
  change BundleFiberSemantics.entry _ (packed g m f Y) (packed g m f (preword g ha j x))=_ at ep
  rw [ep]
  have he := congrArg (m+·) (bitsWidth g)
  rw [show FreeBundleSemantics.pick (m+aux L a) m g.layout.h=FreeBundleSemantics.pick _ m g.layout.h from congrArg (fun t => FreeBundleSemantics.pick t m g.layout.h) he.symm]
  exact ⟨mul_comm ..,rfl⟩

open LinearFreeEndpointBanksRAM (Endpoint)
open FreeFrameGeneratedEndpoint (Slots)
def slots {stars : ℕ} {dst : Bool} (e : Endpoint L a stars dst) : Slots L a stars :=
  ⟨e.A,e.o,e.distinct,e.order,e.slots,e.basisOrder,e.reads,dst⟩

/-- The chart tape is the actual emitted free endpoint table, on either its
source or its destination orientation. -/
theorem emitted {stars : ℕ} {dst : Bool} (e : Endpoint L a stars dst) (ha : Even a) (C : Coord H K L a)
    (front : H ≃ FreeFramePackedAlign.Head ((slots e).layout e.v e.h e.pivot))
    (back : K ≃ FreeFramePackedAlign.Tail ((slots e).layout e.v e.h e.pivot))
    (he : (FreeFrameCompiledKernel.pull (finCongr (congrArg Nat.succ ((slots e).dimension e.first)))).trans
      (FreeFrameCompiledKernel.flat C _ front back)=(slots e).chart ha)
    (hc : ∀ j : Fin (ChargedFrameMasksRAM.d L a), j.val<e.h →
      AdaptiveLabelFrames.dot (gram (label e.v)) ((slots e).chart ha (unit j))=0) :
    let g := (slots e).geometry ha e.v C e.h e.pivot e.first front back he hc
    (chart g ha m f).tape=e.auxiliary ha m f := by
  intro g
  have hb : g.nativeChart=(slots e).chart ha := he
  have hp : g.position (FreeFramePackedIngress.pivot g.layout)=e.pivot := by
    apply Fin.ext
    change e.h+(e.pivot.val-e.h)=e.pivot.val
    have := e.first.1; omega
  change LinearAuxiliaryEndpointRAM.table _ _ _ _ _=_
  simp only [matrix,hb,hp]
  rfl

end
end AdaptiveDFT.FreeFrameEndpointEntry


