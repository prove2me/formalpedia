-- Prove2me | Definitions.hex_43.hex_20.Def_DSubmissionMultiscaleRectangleAction
-- name    : DSubmissionMultiscaleRectangleAction
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T06:34:31.861555+00:00
-- url     : https://prove2.me/theorems/4320ec47-d60b-554e-9d40-b4e95060699f
-- title:
--   D module Submission.Multiscale.RectangleAction
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_f8.hex_a0.Def_DSubmissionMultiscaleFreeBundleZero
import Definitions.hex_a0.hex_c8.Def_DSubmissionAdaptiveNativeFreePreparedPlanRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # The output of a free rectangle for arbitrary endpoint charts

This generalizes `FreeFrameQueryAction.positive` and `FreeFrameRectangleAction.image`
from the explicit Gram-space charts to arbitrary signed endpoint charts `E`
and arbitrary per-query route charts `RC`. The rectangle output at a
destination label is the scaled mask convolution of a per-query coefficient
`coeff` with the source rows. `coeff` is built from the charts alone and does
not depend on the bank data. A geometry then proves that `coeff`, composed
with whatever produced the source rows, is its crossed bundle. -/

namespace Multiscale.RectangleAction
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.Binary Finset
open AdaptiveDFT
open AdaptiveDFT.ChargedBundleSemantics (Chart code reindex)
open AdaptiveDFT.FreeRectangleEndpointsRAM (dataRow mapAt)
open AdaptiveDFT.MiddleGradeInjectionRAM (Data)
open AdaptiveDFT.RectangleCallbackLedgerRAM (AtWidth)
open AdaptiveDFT.AdaptiveAxisPassRAM (ChildPort)
noncomputable section

abbrev Local (ell : ℕ) := AdaptiveLinearCover.Bits (Fin ell)

/-- The per-query chart coefficient between a source rectangle label `b` and a
destination rectangle label `t`. It sums, over destination endpoint addresses
`z`, the destination bundle-and-gather entry with its route sign, times the
source scatter-and-bundle entry at the matched source address with its route
sign. Define it from `E` and `RC` only, with the exact sign conventions
of `FreeQueryMixingRAM`/`FreeBundleSemantics` (see `FreeFrameQueryAction.collect`
and `positive` for the old instance). -/
def coeff {H m f ell : ℕ} (hs hd : ℕ) (E : Bool → Local ell → Chart (f*(2*H)))
    (RC : Bool → Fin m → Local ell → Chart (f*(2*H))) (j : Fin m) (b t : Local ell)
    (y x : Bits (f*(2*H))) : ℂ :=
  ∑ z : Bits (f*(2*H)),
    FreeQueryMixingRAM.signedValue (code (RC true j t) z).2
      (FreeBundleSemantics.targetEntry (m:=m) (h:=hd) (E true t) y z) *
    FreeQueryMixingRAM.signedValue
      (code (RC false j b) ((reindex (RC false j b)).symm (reindex (RC true j t) z))).2
      (FreeBundleSemantics.sourceEntry (m:=m) (h:=hs) (E false b)
        ((reindex (RC false j b)).symm (reindex (RC true j t) z)) x)

theorem collect {I J P : Type*} [Fintype I] [Fintype J] [Fintype P]
    (r : I → ℕ) (s : I → J → ℕ) (t : I → ℂ) (u : I → J → P → ℂ) (d : J → P → ℂ) (w : J → ℂ) :
    (∑ i,t i*FreeQueryMixingRAM.signedValue (r i)
      (∑ j,w j*FreeRectangleEndpointsRAM.signed (s i j) (∑ p,u i j p*d j p)))=
    ∑ j,∑ p,w j*(∑ i,FreeQueryMixingRAM.signedValue (r i) (t i)*
      FreeQueryMixingRAM.signedValue (s i j) (u i j p))*d j p := by
  have h (b : ℕ) (z : ℂ) : FreeQueryMixingRAM.signedValue b z=FreeRectangleEndpointsRAM.signed b 1*z :=
    ChargedBundleSemantics.signed_eq b z
  simp_rw [h,ChargedBundleSemantics.signed_eq (s _ _) (∑ _,_),mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl; intro j _
  rw [sum_comm]
  apply sum_congr rfl; intro p _
  apply sum_congr rfl; intro i _
  ring

/-- One positive one-based rank of query `j`, on arbitrary source data. -/
theorem positive {H m f ell : ℕ} (hs hd : ℕ) (use : Handler ChildPort) (j : Fin m)
    (rank rin : ℕ) (hr : rank≠0) (hR : rank≤rin) (hf : 0<f) (hH : 0<H)
    (hspan : m+hs≤H)
    (scale : ℂ) (S : Tape FreeRectangleEndpointsRAM.Descriptor.T) (spec : Tape ℂ)
    (A D : FreeQueryMixingRAM.Routes.T) (X : Data)
    (hSpec : spec.len=2^ell) (hS : S.len=2^ell)
    (E : Bool → Local ell → Chart (f*(2*H)))
    (RC : Bool → Fin m → Local ell → Chart (f*(2*H)))
    (hC : ∀ b, mapAt S (FlatLabelConvolutionRAM.pack ell b)=(E false b).tape)
    (hA : ∀ b,A.look (FlatLabelConvolutionRAM.pack ell b) (Tape.empty _)=(RC false j b).tape)
    (hD : ∀ b,D.look (FlatLabelConvolutionRAM.pack ell b) (Tape.empty _)=(RC true j b).tape)
    (price cap : ℕ) (huse : AtWidth use (f*(2*hs)) price cap)
    (hcap : spec.len+2*(spec.len*2^(f*(2*H)))+2^(f*(2*H))*2^ell+rank+ell+5≤cap)
    (mask : Local ell → ℂ)
    (hspec : ∀ u, spec.look (FlatLabelConvolutionRAM.pack ell u) 0=
      AdaptiveLinearCover.walsh mask u/Fintype.card (Local ell))
    (t : Local ell) (y : Bits (f*(2*H))) :
    let V := 2^(f*(2*H))
    let U := FreeRectangleBoundaryRAM.prepared use H m hs f rin scale S X
    let B := FreeQueryMixingRAM.edgeImage ell V rank spec A D U
    scale*(∑ z : Bits (f*(2*H)),
      FreeBundleSemantics.targetEntry (m:=m) (h:=hd) (E true t) y z*
      B.look (FlatLabelConvolutionRAM.pack ell t*V+(bits _).loc z) 0)=
    ∑ b : Local ell, ∑ x : Bits (f*(2*H)),
      (scale*mask (t+b))*coeff hs hd E RC j b t y x*
      (dataRow false S X (FlatLabelConvolutionRAM.pack ell b) (rank-1)).look ((bits _).loc x) 0 := by
  classical
  intro V U B
  let R := fun dst => RC dst j
  let pos := FlatLabelConvolutionRAM.pack ell
  let zSrc := fun z b => (reindex (R false b)).symm (reindex (R true t) z)
  let u := fun z b x => FreeBundleSemantics.sourceEntry (m:=m) (h:=hs) (E false b) (zSrc z b) x
  let d := fun b (w : Bits (f*(2*H))) => (dataRow false S X (pos b) (rank-1)).look ((bits _).loc w) 0
  let tar := fun z => FreeBundleSemantics.targetEntry (m:=m) (h:=hd) (E true t) y z
  let key := fun z => code (R true t) z
  have bd : FreeQueryMixingRAM.Bounded spec.len V D := by
    intro n hn i hi
    obtain ⟨b,hb⟩ := (FlatLabelConvolutionRAM.packEquiv ell).surjective ⟨n,hSpec ▸ hn⟩
    have he : pos b=n := congrArg Fin.val hb
    rw [←he,FreeQueryMixingRAM.chartAt,hD]
    exact ((R true b).bounded i (hi.trans_eq (R true b).length.symm)).1.trans_eq (R true b).length
  have read (z : Bits (f*(2*H))) :
      B.look (pos t*V+(bits _).loc z) 0=FreeQueryMixingRAM.signedValue (key z).2
        (∑ b,mask (t+b)*FreeRectangleEndpointsRAM.signed (code (R false b) (zSrc z b)).2 (∑ w,u z b w*d b w)) := by
    have h := FreeBundleZero.query_sources use H m hs f rin ell rank scale S spec A D X
      hH hspan hf hr hR hSpec hS (E false) (R false) hC hA bd price cap huse hcap mask hspec t z
    let e := FreeQueryMixingRAM.chartAt D (pos t) ((bits _).loc z)
    have he : e=key z := congrArg (fun M : Tape (ℕ×ℕ) => M.look ((bits _).loc z) (0,0)) (hD t)
    let n := (bits _).index.symm ⟨e.1,bd _ (hSpec ▸ FlatLabelConvolutionRAM.pack_lt ell t) _ ((bits _).bd z)⟩
    have hn : n=reindex (R true t) z := by
      apply (bits _).inj
      change (bits _).loc n=(bits _).loc (ChargedBundleSemantics.wordAt _ _)
      rw [ChargedBundleSemantics.wordAt_loc]
      exact (congrArg Fin.val ((bits _).index.apply_symm_apply _)).trans (congrArg Prod.fst he)
    let mix := fun (w0 : Bits (f*(2*H))) =>
      ∑ b, mask (t+b)*FreeRectangleEndpointsRAM.signed (code (R false b) ((reindex (R false b)).symm w0)).2
        (∑ w,FreeBundleSemantics.sourceEntry (m:=m) (h:=hs)
          (E false b) ((reindex (R false b)).symm w0) w*d b w)
    have result : B.look _ 0=FreeQueryMixingRAM.signedValue e.2 (mix n) := h
    exact result.trans (congrArg₂ (fun k i => FreeQueryMixingRAM.signedValue k (mix i)) (congrArg Prod.snd he) hn)
  change scale*(∑ z,tar z*B.look (pos t*V+(bits _).loc z) 0)=_
  simp_rw [read]
  rw [collect,mul_sum]
  apply sum_congr rfl; intro b _
  rw [mul_sum]
  apply sum_congr rfl; intro x _
  unfold coeff
  ring

/-- Arbitrary-data output of one free rectangle. -/
theorem image {H m f ell : ℕ} (hs hd : ℕ)
    (use : Handler ChildPort) (rin rout : ℕ) (hf : 0 < f)
    (hspan : ∀ dst : Bool, m + (if dst then hd else hs) ≤ H)
    (hm : 0 < m)
    (scale : ℂ) (S D : Tape FreeRectangleEndpointsRAM.Descriptor.T) (spec : Tape ℂ)
    (R : FreePreparedPlanRAM.Ranks.T) (A B : (Ty.a FreeQueryMixingRAM.Routes).T) (X : Data)
    (hSpec : spec.len = 2^ell) (hS : S.len = 2^ell) (hD : D.len = 2^ell)
    (E : Bool → Local ell → Chart (f*(2*H)))
    (RC : Bool → Fin m → Local ell → Chart (f*(2*H)))
    (hC : ∀ dst b, mapAt (if dst then D else S) (FlatLabelConvolutionRAM.pack ell b) = (E dst b).tape)
    (hMaps : ∀ dst (j : Fin m) b, ((if dst then B else A).look j.val (Tape.empty _)).look
        (FlatLabelConvolutionRAM.pack ell b) (Tape.empty _) = (RC dst j b).tape)
    (price : Bool → ℕ) (cap : ℕ)
    (huse : ∀ dst : Bool, 0 < (if dst then rout else rin) →
      AtWidth use (f*(2*(if dst then hd else hs))) (price dst) cap)
    (hcap : spec.len + 2*(spec.len*2^(f*(2*H))) + 2^(f*(2*H))*2^ell + rin + ell + 5 ≤ cap)
    (mask : Local ell → ℂ)
    (hspec : ∀ u, spec.look (FlatLabelConvolutionRAM.pack ell u) 0 =
      AdaptiveLinearCover.walsh mask u / Fintype.card (Local ell))
    (t : Local ell) (r : Fin rout)
    (hrank : ∀ j : Fin m, (R.look j.val (Tape.empty _)).look r.val 0 ≤ rin)
    (y : Bits (f*(2*H))) :
    let V := 2^(f*(2*H))
    let Q := FreePreparedPlanRAM.queries m R A B
    FreeQueryMixingRAM.valueAt (FreeRectangleBoundaryRAM.image use H m hs hd f rin rout ell V scale S D spec Q X)
      (FlatLabelConvolutionRAM.pack ell t) r.val ((bits _).loc y) =
    ∑ b : Local ell, scale * mask (t + b) *
      ∑ j : Fin m, let rank := (R.look j.val (Tape.empty _)).look r.val 0
        if rank = 0 then 0 else
          ∑ x : Bits (f*(2*H)), coeff hs hd E RC j b t y x *
            (dataRow false S X (FlatLabelConvolutionRAM.pack ell b) (rank - 1)).look ((bits _).loc x) 0 := by
  classical
  intro V Q
  let pos := FlatLabelConvolutionRAM.pack ell
  let U := FreeRectangleBoundaryRAM.prepared use H m hs f rin scale S X
  let op := fun z => FreeBundleSemantics.targetEntry (m:=m) (h:=hd) (E true t) y z
  let rank := fun j : Fin m => (R.look j.val (Tape.empty _)).look r.val 0
  have hsp : m+hs ≤ H := hspan false
  have hdp : m+hd ≤ H := hspan true
  have hh : 0<H := by omega
  have h := FreeBundleZero.target_queries use H m hs hd f rin rout ell scale S D spec Q X (pos t) r.val
    hh hdp hf (hD ▸ FlatLabelConvolutionRAM.pack_lt _ _) (hSpec ▸ FlatLabelConvolutionRAM.pack_lt _ _)
    r.isLt (E true t) (hC true t) (price true) cap (huse true (Nat.zero_lt_of_lt r.isLt)) y
  rw [h,mul_sum,show Q.len=m from rfl,sum_range]
  let datum := fun (b : Local ell) j (x : Bits (f*(2*H))) =>
    (dataRow false S X (pos b) (rank j-1)).look ((bits _).loc x) 0
  let F := fun b j => if rank j=0 then 0 else ∑ x,coeff hs hd E RC j b t y x*datum b j x
  have atQuery (j : Fin m) : scale*(∑ z : Bits (f*(2*H)),op z*
      (FreeQueryMixingRAM.edgeAt ell V spec Q U j.val r.val).look (pos t*V+(bits _).loc z) 0)=
      ∑ b,scale*mask (t+b)*F b j := by
    have hr : FreeQueryMixingRAM.queryAt Q j.val=(R.look j.val (Tape.empty _),A.look j.val (Tape.empty _),B.look j.val (Tape.empty _)) := by
      change (Tape.tab m _).look j.val _=_
      rw [Tape.look_tab,if_pos j.isLt]
    simp only [FreeQueryMixingRAM.edgeAt,hr]
    by_cases hz : rank j=0
    · simp [F,show (R.look j.val (Tape.empty _)).look r.val 0=0 from hz,
        FreeQueryMixingRAM.edgeImage,Tape.look_tab,hz]
    have hin : 0<rin := (Nat.pos_of_ne_zero hz).trans_le (hrank j)
    have ep := positive (m:=m) hs hd use j (rank j) rin hz (hrank j) hf hh hsp
      scale S spec (A.look j.val (Tape.empty _)) (B.look j.val (Tape.empty _)) X hSpec hS E RC
      (hC false) (hMaps false j) (hMaps true j) (price false) cap (huse false hin)
      (le_trans (by gcongr; exact hrank j) hcap) mask hspec t y
    refine ep.trans ?_
    apply sum_congr rfl; intro b _
    change (∑ x,(scale*mask (t+b))*coeff hs hd E RC j b t y x*datum b j x)=_
    simp only [F,if_neg hz,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  change (∑ j : Fin m,scale*(∑ z,op z*(FreeQueryMixingRAM.edgeAt ell V spec Q U j.val r.val).look (pos t*V+(bits _).loc z) 0))=
    ∑ b,scale*mask (t+b)*∑ j,F b j
  simp only [atQuery,mul_sum]
  exact sum_comm


end
end Multiscale.RectangleAction


