-- Prove2me | Definitions.hex_33.hex_e6.Def_DSubmissionAdaptiveNativeFreeFrameQueryAction
-- name    : DSubmissionAdaptiveNativeFreeFrameQueryAction
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T22:11:37.652163+00:00
-- url     : https://prove2.me/theorems/33e62ee4-3972-510f-920f-51effa63f773
-- title:
--   D module Submission.AdaptiveNative.FreeFrameQueryAction
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_7b.hex_8e.Def_DSubmissionAdaptiveNativeFreeFrameCanonicalBinding

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # One occupied free query on an arbitrary source bank

The exact source-inverse address from the convolution is contracted against
the destination Walsh child. Each source-label coefficient multiplies the
same normalized frame operator as a charged query. -/
namespace AdaptiveDFT.FreeFrameQueryAction
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.Binary Finset
open AdaptiveProductChart (Anchors)
open PairedWalshProduct (Address PackedHalf)
open ChargedFrameKernel (aux bundle)
open FreeFrameEndpointEntry (original chart)
open FreeFrameMatchedEntry (route)
open FreeFrameSupport (atWord)
open FreeFramePhysicalEntry (W)
open FreeFrameCanonicalBinding (canonical geometry valid)
open LinearFreeEndpointBanksRAM (Orthogonal)
open LinearFreeChartNumbering (Proper)
open LinearFreeProjectionRAM (Words)
open ChargedBundleSemantics (Chart code reindex)
open FreeRectangleEndpointsRAM (dataRow)
open MiddleGradeInjectionRAM (Data)
open RectangleCallbackLedgerRAM (AtWidth)
open AdaptiveAxisPassRAM (ChildPort)
noncomputable section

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

abbrev Local (ell : ℕ) := AdaptiveLinearCover.Bits (Fin ell)

variable {L a m f ell : ℕ} (ha : Even a) (T : Words.T) (hp : Proper L (a+2) T)
  (v : Bool → Local ell → Anchors L a) (ho : ∀ dst b,Orthogonal ha T hp dst (v dst b))

def auxChart (dst : Bool) (b : Local ell) := chart (geometry ha T hp dst (v dst b) (ho dst b)) ha m f
def routeChart (dst : Bool) (j : Fin m) (b : Local ell) :=
  route (geometry ha T hp dst (v dst b) (ho dst b)) j dst (valid ha T hp dst (v dst b) (ho dst b)) f

set_option maxHeartbeats 2000000 in
/-- One positive one-based rank in the actual convolution, including its
destination child and scalar. No assumptions on the source bank data. -/
theorem positive (use : Handler ChildPort) (j : Fin m) (rank rin : ℕ) (hr : rank≠0) (hR : rank≤rin)
    (hf : 0<f) (hs : 0<FreeFrameCanonicalBinding.ht L a T false)
    (hspan : m+FreeFrameCanonicalBinding.ht L a T false ≤ m+aux L a)
    (scale : ℂ) (S : Tape FreeRectangleEndpointsRAM.Descriptor.T) (spec : Tape ℂ)
    (A D : FreeQueryMixingRAM.Routes.T) (X : Data)
    (hSpec : spec.len=2^ell) (hS : S.len=2^ell)
    (hC : ∀ b, FreeRectangleEndpointsRAM.mapAt S (FlatLabelConvolutionRAM.pack ell b)=
        (auxChart (m:=m) (f:=f) ha T hp v ho false b).tape)
    (hA : ∀ b,A.look (FlatLabelConvolutionRAM.pack ell b) (Tape.empty _)=(routeChart (f:=f) ha T hp v ho false j b).tape)
    (hD : ∀ b,D.look (FlatLabelConvolutionRAM.pack ell b) (Tape.empty _)=(routeChart (f:=f) ha T hp v ho true j b).tape)
    (price cap : ℕ) (huse : AtWidth use (f*(2*FreeFrameCanonicalBinding.ht L a T false)) price cap)
    (hcap : let V := 2^(f*(2*(m+aux L a))); spec.len+2*(spec.len*V)+V*2^ell+rank+ell+5≤cap)
    (mask : Local ell → ℂ)
    (hspec : ∀ u, spec.look (FlatLabelConvolutionRAM.pack ell u) 0=AdaptiveLinearCover.walsh mask u/Fintype.card (Local ell))
    (t : Local ell) (y : Address (PackedHalf m (aux L a) f)) :
    let H := m+aux L a
    let V := 2^(f*(2*H))
    let U := FreeRectangleBoundaryRAM.prepared use H m (FreeFrameCanonicalBinding.ht L a T false) f rin scale S X
    let B := FreeQueryMixingRAM.edgeImage ell V rank spec A D U
    let Y := original m (aux L a) f y
    scale*(∑ z : W L a m f,
      FreeBundleSemantics.targetEntry (m:=m) (h:=FreeFrameCanonicalBinding.ht L a T true)
        (auxChart ha T hp v ho true t) Y z*
      B.look (FlatLabelConvolutionRAM.pack ell t*V+(bits _).loc z) 0)=
    ∑ b : Local ell, ∑ x : Address (PackedHalf m (aux L a) f),
      (scale*mask (t+b))*((2:ℂ)^((L*a+2)*f)*bundle ha (v false b) (v true t) j y x)*
      (dataRow false S X (FlatLabelConvolutionRAM.pack ell b) (rank-1)).look (PackedWalshGauge.address m (aux L a) f x).val 0 := by
  classical
  intro H V U B Y
  let E := auxChart (m:=m) (f:=f) ha T hp v ho
  let R := fun dst => routeChart (f:=f) ha T hp v ho dst j
  let pos := FlatLabelConvolutionRAM.pack ell
  let zSrc := fun z b => (reindex (R false b)).symm (reindex (R true t) z)
  let u := fun z b x => FreeBundleSemantics.sourceEntry (m:=m) (h:=FreeFrameCanonicalBinding.ht L a T false) (E false b) (zSrc z b) x
  let d := fun b (w : W L a m f) => (dataRow false S X (pos b) (rank-1)).look ((bits _).loc w) 0
  let tar := fun z => FreeBundleSemantics.targetEntry (m:=m) (h:=FreeFrameCanonicalBinding.ht L a T true) (E true t) Y z
  let key := fun z => code (R true t) z
  have bd : FreeQueryMixingRAM.Bounded spec.len V D := by
    intro n hn i hi
    obtain ⟨b,hb⟩ := (FlatLabelConvolutionRAM.packEquiv ell).surjective ⟨n,hSpec ▸ hn⟩
    have he : pos b=n := congrArg Fin.val hb
    rw [←he,FreeQueryMixingRAM.chartAt,hD]
    exact ((R true b).bounded i (hi.trans_eq (R true b).length.symm)).1.trans_eq (R true b).length
  have read (z : W L a m f) :
      B.look (pos t*V+(bits _).loc z) 0=FreeQueryMixingRAM.signedValue (key z).2
        (∑ b,mask (t+b)*FreeRectangleEndpointsRAM.signed (code (R false b) (zSrc z b)).2 (∑ w,u z b w*d b w)) := by
    have h := FreeBundleSemantics.query_sources use H m (FreeFrameCanonicalBinding.ht L a T false) f rin ell rank scale S spec A D X
      (by change 0 < m+aux L a; have := j.isLt; omega) hspan hs hf hr hR hSpec hS (E false) (R false) hC hA bd price cap huse hcap mask hspec t z
    let e := FreeQueryMixingRAM.chartAt D (pos t) ((bits _).loc z)
    have he : e=key z := congrArg (fun M : Tape (ℕ×ℕ) => M.look ((bits _).loc z) (0,0)) (hD t)
    let n := (bits _).index.symm ⟨e.1,bd _ (hSpec ▸ FlatLabelConvolutionRAM.pack_lt ell t) _ ((bits _).bd z)⟩
    have hn : n=reindex (R true t) z := by
      apply (bits _).inj
      change (bits _).loc n=(bits _).loc (ChargedBundleSemantics.wordAt _ _)
      rw [ChargedBundleSemantics.wordAt_loc]
      exact (congrArg Fin.val ((bits _).index.apply_symm_apply _)).trans (congrArg Prod.fst he)
    let mix := fun (w0 : W L a m f) =>
      ∑ b, mask (t+b)*FreeRectangleEndpointsRAM.signed (code (R false b) ((reindex (R false b)).symm w0)).2
        (∑ w,FreeBundleSemantics.sourceEntry (m:=m) (h:=FreeFrameCanonicalBinding.ht L a T false)
          (E false b) ((reindex (R false b)).symm w0) w*d b w)
    have result : B.look _ 0=FreeQueryMixingRAM.signedValue e.2 (mix n) := h
    exact result.trans (congrArg₂ (fun k i => FreeQueryMixingRAM.signedValue k (mix i)) (congrArg Prod.snd he) hn)
  change scale*(∑ z,tar z*B.look (pos t*V+(bits _).loc z) 0)=_
  simp_rw [read]
  rw [collect]
  rw [mul_sum]
  apply sum_congr rfl; intro b _
  rw [mul_sum,←(original m (aux L a) f).sum_comp]
  apply sum_congr rfl; intro x _
  let g := geometry ha T hp false (v false b) (ho false b)
  let h := geometry ha T hp true (v true t) (ho true t)
  let vs := valid ha T hp false (v false b) (ho false b)
  let vt := valid ha T hp true (v true t) (ho true t)
  have e := FreeFramePhysicalEntry.coefficient_inverse g h ha j vs vt y x
  have hmul := FreeFramePhysicalEntry.unnormalized ha (canonical ha T hp) (v false b) (v true t) g h j vs vt
    (FreeFrameCanonicalBinding.compatible ha T hp j (v false b) (v true t) (ho false b) (ho true t)) (scale*mask (t+b)) y x
  change scale*(mask (t+b)*(∑ z : W L a m f,atWord h ha j true vt y z*atWord g ha j false vs x (zSrc z b))*d b (original m (aux L a) f x))=_
  change FreeFramePhysicalEntry.coefficient g h ha j vs vt y x=(∑ z : W L a m f,atWord h ha j true vt y z*atWord g ha j false vs x (zSrc z b)) at e
  rw [←e]
  change scale*(mask (t+b)*_*(dataRow false S X (pos b) (rank-1)).look ((bits _).loc (original m (aux L a) f x)) 0)=_
  rw [FreeFrameEndpointEntry.original_loc]
  linear_combination (dataRow false S X (pos b) (rank-1)).look (PackedWalshGauge.address m (aux L a) f x).val 0 * hmul

end
end AdaptiveDFT.FreeFrameQueryAction


