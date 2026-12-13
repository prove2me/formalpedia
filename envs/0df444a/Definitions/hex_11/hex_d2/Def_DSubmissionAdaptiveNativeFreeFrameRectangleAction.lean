-- Prove2me | Definitions.hex_11.hex_d2.Def_DSubmissionAdaptiveNativeFreeFrameRectangleAction
-- name    : DSubmissionAdaptiveNativeFreeFrameRectangleAction
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T22:12:12.973103+00:00
-- url     : https://prove2.me/theorems/11d24171-5968-58dd-8da1-38cdd44171a1
-- title:
--   D module Submission.AdaptiveNative.FreeFrameRectangleAction
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_33.hex_e6.Def_DSubmissionAdaptiveNativeFreeFrameQueryAction
import Definitions.hex_a0.hex_c8.Def_DSubmissionAdaptiveNativeFreePreparedPlanRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # All query ranks in one compiled free rectangle -/
namespace AdaptiveDFT.FreeFrameRectangleAction
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.Binary Finset
open AdaptiveProductChart (Anchors)
open PairedWalshProduct (Address PackedHalf)
open ChargedFrameKernel (aux bundle)
open FreeFrameEndpointEntry (original)
open FreeFrameCanonicalBinding (ht)
open FreeFrameQueryAction (Local auxChart routeChart)
open LinearFreeEndpointBanksRAM (Orthogonal)
open LinearFreeChartNumbering (Proper)
open LinearFreeProjectionRAM (Words)
open FreeRectangleEndpointsRAM (dataRow mapAt)
open MiddleGradeInjectionRAM (Data)
open RectangleCallbackLedgerRAM (AtWidth)
open AdaptiveAxisPassRAM (ChildPort)
noncomputable section

set_option maxHeartbeats 2200000 in
/-- Arbitrary-data output of a complete physical free rectangle. The two
children use the actual prefix widths, and the absent one-based ranks
contribute zero to the sum over physical queries. -/
theorem image {L a m f ell : ℕ} (ha : Even a) (T : Words.T) (hp : Proper L (a+2) T)
    (v : Bool → Local ell → Anchors L a) (ho : ∀ dst b,Orthogonal ha T hp dst (v dst b))
    (use : Handler ChildPort) (rin rout : ℕ) (hf : 0<f) (hpos : ∀ dst,0<ht L a T dst)
    (hspan : ∀ dst, m+ht L a T dst ≤ m+aux L a)
    (scale : ℂ) (S D : Tape FreeRectangleEndpointsRAM.Descriptor.T) (spec : Tape ℂ)
    (R : FreePreparedPlanRAM.Ranks.T) (A B : (Ty.a FreeQueryMixingRAM.Routes).T) (X : Data)
    (hSpec : spec.len=2^ell) (hS : S.len=2^ell) (hD : D.len=2^ell)
    (hC : ∀ dst b,mapAt (if dst then D else S) (FlatLabelConvolutionRAM.pack ell b)=
        (auxChart (m:=m) (f:=f) ha T hp v ho dst b).tape)
    (hMaps : ∀ dst (j : Fin m) b,((if dst then B else A).look j.val (Tape.empty _)).look
        (FlatLabelConvolutionRAM.pack ell b) (Tape.empty _)=(routeChart (f:=f) ha T hp v ho dst j b).tape)
    (price : Bool → ℕ) (cap : ℕ) (huse : ∀ dst,0<(if dst then rout else rin) → AtWidth use (f*(2*ht L a T dst)) (price dst) cap)
    (hcap : let V := 2^(f*(2*(m+aux L a))); spec.len+2*(spec.len*V)+V*2^ell+rin+ell+5≤cap)
    (mask : Local ell → ℂ)
    (hspec : ∀ u, spec.look (FlatLabelConvolutionRAM.pack ell u) 0=AdaptiveLinearCover.walsh mask u/Fintype.card (Local ell))
    (t : Local ell) (r : Fin rout) (hrank : ∀ j : Fin m,(R.look j.val (Tape.empty _)).look r.val 0≤rin)
    (y : Address (PackedHalf m (aux L a) f)) :
    let H := m+aux L a
    let V := 2^(f*(2*H))
    let Q := FreePreparedPlanRAM.queries m R A B
    FreeQueryMixingRAM.valueAt (FreeRectangleBoundaryRAM.image use H m (ht L a T false) (ht L a T true)
      f rin rout ell V scale S D spec Q X) (FlatLabelConvolutionRAM.pack ell t) r.val
      (PackedWalshGauge.address m (aux L a) f y).val =
    ∑ b : Local ell,(scale*mask (t+b))*((2:ℂ)^((L*a+2)*f)*
      ∑ j : Fin m, let rank := (R.look j.val (Tape.empty _)).look r.val 0
        if rank=0 then 0 else ∑ x : Address (PackedHalf m (aux L a) f),bundle ha (v false b) (v true t) j y x*
          (dataRow false S X (FlatLabelConvolutionRAM.pack ell b) (rank-1)).look (PackedWalshGauge.address m (aux L a) f x).val 0) := by
  classical
  intro H V Q
  let hs := ht L a T false
  let hd := ht L a T true
  let E := auxChart (m:=m) (f:=f) ha T hp v ho
  let pos := FlatLabelConvolutionRAM.pack ell
  let Y := original m (aux L a) f y
  let U := FreeRectangleBoundaryRAM.prepared use H m hs f rin scale S X
  let op := fun z => FreeBundleSemantics.targetEntry (m:=m) (h:=hd) (E true t) Y z
  let rank := fun j : Fin m => (R.look j.val (Tape.empty _)).look r.val 0
  have hh : 0<H := by change 0 < m+(L*a+1); omega
  have h := FreeBundleSemantics.target_queries use H m hs hd f rin rout ell scale S D spec Q X (pos t) r.val
    hh (hspan true) (hpos true) hf (hD ▸ FlatLabelConvolutionRAM.pack_lt _ _) (hSpec ▸ FlatLabelConvolutionRAM.pack_lt _ _)
    r.isLt (E true t) (hC true t) (price true) cap (huse true (Nat.zero_lt_of_lt r.isLt)) Y
  rw [←FreeFrameEndpointEntry.original_loc]
  rw [h,mul_sum,show Q.len=m from rfl,sum_range]
  let P := (2:ℂ)^((L*a+2)*f)
  let datum := fun (b : Local ell) j (x : Address (PackedHalf m (aux L a) f)) =>
    (dataRow false S X (pos b) (rank j-1)).look (PackedWalshGauge.address m (aux L a) f x).val 0
  let F := fun b j => if rank j=0 then 0 else ∑ x,bundle ha (v false b) (v true t) j y x*datum b j x
  have atQuery (j : Fin m) : scale*(∑ z : FreeFramePhysicalEntry.W L a m f,op z*
      (FreeQueryMixingRAM.edgeAt ell V spec Q U j.val r.val).look (pos t*V+(bits _).loc z) 0)=
      ∑ b,(scale*mask (t+b))*(P*F b j) := by
    have hr : FreeQueryMixingRAM.queryAt Q j.val=(R.look j.val (Tape.empty _),A.look j.val (Tape.empty _),B.look j.val (Tape.empty _)) := by
      change (Tape.tab m _).look j.val _=_
      rw [Tape.look_tab,if_pos j.isLt]
    simp only [FreeQueryMixingRAM.edgeAt,hr]
    by_cases hz : rank j=0
    · simp [F,show (R.look j.val (Tape.empty _)).look r.val 0=0 from hz,
        FreeQueryMixingRAM.edgeImage,Tape.look_tab,hz]
    have ep := FreeFrameQueryAction.positive ha T hp v ho use j (rank j) rin hz (hrank j) hf (hpos false) (hspan false)
      scale S spec (A.look j.val (Tape.empty _)) (B.look j.val (Tape.empty _)) X hSpec hS (hC false) (hMaps false j)
      (hMaps true j) (price false) cap (huse false ((Nat.pos_of_ne_zero hz).trans_le (hrank j))) (le_trans (by gcongr; exact hrank j) hcap)
      mask hspec t y
    refine ep.trans ?_
    apply sum_congr rfl; intro b _
    change (∑ x,(scale*mask (t+b))*(P*bundle ha (v false b) (v true t) j y x)*datum b j x)=_
    simp only [F,if_neg hz,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  change (∑ j : Fin m,scale*(∑ z,op z*(FreeQueryMixingRAM.edgeAt ell V spec Q U j.val r.val).look (pos t*V+(bits _).loc z) 0))=
    ∑ b,(scale*mask (t+b))*(P*∑ j,F b j)
  simp only [atQuery,mul_sum]
  exact sum_comm

end
end AdaptiveDFT.FreeFrameRectangleAction


