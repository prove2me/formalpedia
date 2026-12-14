-- Prove2me | Definitions.hex_a9.hex_b0.Def_DSubmissionAdaptiveNativeChargedPlanSemantics2
-- name    : DSubmissionAdaptiveNativeChargedPlanSemantics2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:06:59.413845+00:00
-- url     : https://prove2.me/theorems/a9b01954-0edf-51e6-827d-067b21332258
-- title:
--   D module Submission.AdaptiveNative.ChargedPlanSemantics
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_4a.hex_10.Def_DSubmissionAdaptiveNativeChargedPreparedPlanRAM2
import Definitions.hex_3b.hex_d6.Def_DSubmissionAdaptiveNativeChargedBundleSemantics
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Arbitrary-data action of the emitted charged plans -/

namespace AdaptiveDFT.ChargedPlanSemantics
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.Binary Finset
open AdaptiveAxisPassRAM (ChildPort)
open ChargedPreparedPlanRAM (geometry half queryAt queries Ranks)
open ChargedBundleSemantics (Chart code crossed scalar)
open RectangleCallbackLedgerRAM (AtWidth)
open ChargedRectangleSourceRAM (Descriptor)
open ChargedRectangleQueriesRAM (atQuery queryImage)
open MiddleGradeInjectionRAM (Data)
open AdaptiveProductChart (Anchors)
noncomputable section

def frameChart {L a m : ℕ} (f : ℕ) (ha : Even a) (v : Anchors L a) (j : Fin m) (dst : Bool) :
    Chart (f*(2*half L a m)) where
  tape := ChargedFrameChartRAM.forward ha v j.val (m-1-j.val) f dst
  length := by
    rw [ChargedFrameChartRAM.forward_length]
    let s := ChargedFrameBanksRAM.geometry L a j.val (m-1-j.val)
    have he : (ChargedFrameChartRAM.shape j.val (m-1-j.val) v).B=2^half L a m := by
      change s.B = _
      rw [ChargedFrameDirectoryRAM.span j.isLt,ChargedFrameDirectoryRAM.base,half]
      rw [show L*a+1+m=m+L*a+1 by omega]
    rw [ChargedFrameSpectatorsRAM.Shape.V,he,←pow_add,←pow_mul]
    congr 1
    ring
  bounded := ChargedFrameChartRAM.forward_bounded ha v j.val (m-1-j.val) f dst
  injective := ChargedFrameChartRAM.forward_injective ha v j.val (m-1-j.val) f dst

theorem selectedCount {L a m f : ℕ} (ha : Even a) (M : Tape ℕ) (R : Ranks.T) (j : Fin m) :
    (LinearBundleRAM.axes (queryAt (geometry L a m f ha M) R j.val).1.1).card=2*(L*a+2) := by
  let H := half L a m
  change (LinearBundleRAM.axes (LinearBundleAxesRAM.table H m (H-m) j.val)).card=_
  have hm : m≤H := by unfold H half; omega
  rw [LinearBundleAxesRAM.charged_axes j.isLt (Nat.add_sub_of_le hm).le]
  have he : H-m=L*a+1 := by unfold H half; omega
  rw [he,show L*a+1+1=L*a+2 by omega]

/-- The actual charged plan's query readout term, before multiplication
by the rectangle weight and the common power-of-two normalizer. -/
theorem query_value {L a m : ℕ} (f : ℕ) (ha : Even a) (M : Tape ℕ) (R : Ranks.T)
    (h : Handler ChildPort) (U : Data) (j : Fin m) (t : Fin M.len) (r : ℕ)
    (hr : r<(R.look j.val (Tape.empty _)).len) (y : Bits (f*(2*half L a m)))
    (price cap : ℕ) (hf : 0<f)
    (hc : AtWidth h (f*(2*(L*a+2))) price cap) :
    let G := geometry L a m f ha M
    let Q := queries G R
    let V := 2^(f*(2*half L a m))
    let v := fun l : Fin M.len => ChargedFrameWordsRAM.anchors a L (M.look l.val 0)
    let z := (R.look j.val (Tape.empty _)).look r 0
    ChargedRectangleReadoutRAM.term G.2.2 (ChargedRectangleBoundaryRAM.images h f V Q U)
      t.val r ((bits (f*(2*half L a m))).loc y) j.val =
      if z=0 then 0 else ∑ l : Fin M.len, ∑ x : Bits (f*(2*half L a m)),
        crossed (LinearBundleRAM.selected (queryAt G R j.val).1.1)
          (frameChart f ha (v l) j false) (frameChart f ha (v t) j true) y x *
          scalar U (M.look l.val 0) z ((bits _).loc x) := by
  let G := geometry L a m f ha M
  let Q := queries G R
  let k := f*(2*half L a m)
  let V := 2^k
  let v := fun l : Fin M.len => ChargedFrameWordsRAM.anchors a L (M.look l.val 0)
  let id := fun l : Fin M.len => M.look l.val 0
  let q := queryAt G R j.val
  let T := frameChart f ha (v t) j true
  let S := fun l => frameChart f ha (v l) j false
  let X := ChargedRectangleBoundaryRAM.images h f V Q U
  have hj : j.val<Q.len := j.isLt
  have hq : atQuery Q j.val=q := by
    simp [Q,queries,atQuery,Tape.look_tab,j.isLt,q,G,geometry]
  have hD : ChargedRectangleReadoutRAM.chart G.2.2 j.val t.val =
      ChargedFrameChartRAM.chart ha (v t) j.val (m-1-j.val) f true :=
    ChargedFrameDirectoryRAM.readout_at ha v id m f j t
  change ChargedRectangleReadoutRAM.term G.2.2 X t.val r ((bits k).loc y) j.val = _
  rw [ChargedFrameChartRAM.destination_at ha (v t) _ _ f G.2.2 X _ _ _ _ hD]
  have hXR : ChargedRectangleReadoutRAM.queryRow X j.val r = (queryImage h f V U q).look r (Tape.empty _) := by
    simp only [ChargedRectangleReadoutRAM.queryRow,X,ChargedRectangleBoundaryRAM.images,Tape.look_tab,if_pos hj,hq]
  rw [hXR]
  have hxF : 0<q.1.1.len := by change 0<2*half L a m; unfold half; omega
  have haCount : (LinearBundleRAM.axes q.1.1).card=2*(L*a+2) :=
    selectedCount (L:=L) (f:=f) ha M R j
  have hu : 0<f*(LinearBundleRAM.axes q.1.1).card := by rw [haCount]; positivity
  have hp : AtWidth h (f*(LinearBundleRAM.axes q.1.1).card) price cap := by rw [haCount]; exact hc
  let P := ChargedFrameDirectoryRAM.directory ha v id m f false
  have hS : q.2.2.len=M.len := by
    change (P.look j.val (Tape.empty _)).len=M.len
    rw [Tape.look_of_lt P _ (show j.val<P.len from j.isLt)]
    rfl
  have hSrc (l : Fin M.len) (x : Bits k) :
      ChargedRectangleSourceRAM.term (q.2.2.look l.val Descriptor.blank) U (q.2.1.look r 0)
        (code (S l) x).1 = FreeRectangleEndpointsRAM.signed (code (S l) x).2
          (scalar U (id l) (q.2.1.look r 0) ((bits k).loc x)) := by
    have hs : q.2.2.look l.val Descriptor.blank = (id l,ChargedFrameChartRAM.chart ha (v l) j.val (m-1-j.val) f false) :=
      ChargedFrameDirectoryRAM.source_at ha v id m f j l
    rw [hs]
    exact ChargedFrameChartRAM.source_at ha (v l) _ _ f (id l) (q.2.1.look r 0) U ((bits k).loc x)
      (((bits k).bd x).trans_eq (S l).length.symm)
  exact ChargedBundleSemantics.readout h f U q S T id r hr y price cap hxF hu hp hS hSrc

end
end AdaptiveDFT.ChargedPlanSemantics


