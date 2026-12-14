-- Prove2me | Definitions.hex_a6.hex_25.Def_DSubmissionAdaptiveNativeFreeGradeKernelRAM2
-- name    : DSubmissionAdaptiveNativeFreeGradeKernelRAM2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:25:13.575045+00:00
-- url     : https://prove2.me/theorems/a625a190-b6ae-5a04-be17-cca54b17888d
-- title:
--   D module Submission.AdaptiveNative.FreeGradeKernelRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_8b.hex_9a.Def_DSubmissionAdaptiveNativeCompiledBoundaryKernelRAM2
import Definitions.hex_65.hex_a2.Def_DSubmissionAdaptiveNativeFreeFrameNumberedAction2
import Definitions.hex_49.hex_46.Def_DSubmissionAdaptiveNativeFreeRectangleBill2
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Apply the stored free-cover coefficients on every emitted grade lane -/

namespace AdaptiveDFT.FreeGradeKernelRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveAxisPassRAM (ChildPort)
open RectangleCallbackLedgerRAM (AtWidth)
open MiddleGradeInjectionRAM (Data Rectangular)
open ChargedGradeKernelRAM (Labels Words V address applyCoefficients sourceAction)
open ChargedPreparedPlanRAM (Ranks)
open EmittedGradeBankRAM (freeFragment lane)
open CompiledBoundaryKernelRAM (freeBank FreeLanes freeCoefficient)
open FreeRectangleCacheRead (numberedCache)
open LinearFreeCoverPencil (normalization cacheAt)
open LinearFreeDescriptorsRAM (oddCount live outside rank)
open PreparedRectangleInvoice (pieceWidths)
noncomputable section

def billed (h : Handler ChildPort) (U : Data) (f cap : ℕ) (p : ℕ → ℕ) (G : PreparedGradeBoundaryRAM.Rect.T) : Prop :=
  let b := PreparedGradeBoundaryRAM.rectangle.run h (G,U)
  b.OK b.val (WidthRectangleOrdinary.item G+PreparedRectangleInvoice.price p (pieceWidths f G)) cap

def capRequired (L a k m f rin rout : ℕ) : ℕ :=
  let W := (a+2)^L
  let X := V L a m f
  W+3*(W*X)+rin+rout+2*(m+L*a+1)+m+L*k+X+10

theorem endpoint_bound (L s k mask b c : ℕ)
    (J : Fin (AdaptiveLinearCondition.roundBudget (k+1) s))
    (hJ : (LinearCoverLiveSpectrumRAM.active J).Nonempty) (dst : Bool)
    (r : Fin (2^(s*k))) :
    ((LinearFreeMembersRAM.endpoint dst (2^(k+1)) L mask b c (LinearFreeMembersRAM.Z J hJ)).look
       r.val (0,Tape.empty _)).1 < (2^(k+1))^L := by
  unfold LinearFreeMembersRAM.endpoint ChargedFrameWordsRAM.decoded
  rw [Tape.look_tab,if_pos (show r.val<(LinearFreeMembersRAM.ids dst (2^(k+1)) L mask b c
    (LinearFreeMembersRAM.Z J hJ)).len from r.isLt),LinearFreeMembersRAM.ids,Tape.look_tab,
    if_pos (show r.val<(LinearFreeMembersRAM.Z J hJ).len from r.isLt)]
  exact LinearChargedMembersRAM.weave_lt _ _ _ _ _ (Nat.two_pow_pos _)

set_option maxHeartbeats 3000000 in
/-- The actual per-fragment callback contract and rank bounds suffice for
the full numbered free bank. Each coefficient is the one read from that
fragment's source ID, destination ID, cache weight, and live spectrum. -/
theorem lane_and_bill {L a k m f : ℕ} (ha : Even a) (hq : a+2=2^(k+1))
    (h : Handler ChildPort) (rin rout cap : ℕ) (R : Ranks.T) (U : Data) (p : ℕ → ℕ)
    (hf : 0 < f) (hcap : capRequired L a k m f rin rout≤cap)
    (hU : Rectangular ((a+2)^L) rin (V L a m f) U)
    (hRanks : ∀ j < m, ∀ r < rout, (R.look j (Tape.empty _)).look r 0≤rin)
    (hChild : ∀ (u : Fin (oddCount L)) (i : Fin (FreePlanBankRAM.rowCount L k (2*u.val+1))),
      ∀ w ∈ pieceWidths f (freeFragment (freeBank L a k m f) rin rout R u.val i.val).1,
        AtWidth h w (p w) cap)
    (label : Labels L a) (r : Fin rout) (y : Words L a m f)
    (u : Fin (oddCount L)) (i : Fin (FreePlanBankRAM.rowCount L k (2*u.val+1))) :
    let G := freeFragment (freeBank L a k m f) rin rout R u.val i.val
    lane h U label.val r.val (address L a m f y).val G =
      applyCoefficients ha R U label r.val y (fun x => freeCoefficient L a k m f x label u i) ∧
      billed h U f cap p G.1 := by
  intro G
  let s := 2*u.val+1
  let ell := s*k
  let n := 2^ell
  let X := V L a m f
  let W := (a+2)^L
  let norm := normalization L a f
  let P := LinearChargedCoefficientsRAM.products L
  let F := freeBank L a k m f
  let Y := FreePlanFragmentsRAM.atRow F u.val i.val
  have hX : X=2^(f*(2*(m+(L*a+1)))) := by
    change V L a m f=_
    rw [ChargedGradeKernelRAM.volume]
    congr 2
  have hY : Y=cacheAt L k m (L*a+1) f X norm P u.val i.val := by
    dsimp only [Y,FreePlanFragmentsRAM.atRow,FreePlanFragmentsRAM.atLayer,F,freeBank,cacheAt]
    rw [(FreePlanBankRAM.compile_ok L a k m f X ha hq norm P).result]
  obtain ⟨g,hg,j,hj,b,hb,c,hc,hkey⟩ := LinearFreeDescriptorsRAM.bank_complete
    (SparseMiddleGradesRAM.grade L s) (live s k) (outside L k s) (2^s) i.val i.isLt
  have hg' : g<L.choose s := by simpa only [SparseMiddleGradesRAM.grade_len] using hg
  let J : Fin (AdaptiveLinearCondition.roundBudget (k+1) s) :=
    ⟨j,hj.trans_le (LinearFreeDescriptorsRAM.live_le s k)⟩
  let hJ := (LinearFreeDescriptorsRAM.lt_live_iff J).mp hj
  let mask := (SparseMiddleGradesRAM.grade L s).look g 0
  let E := fun dst => LinearFreeMembersRAM.endpoint dst (2^(k+1)) L mask b c (LinearFreeMembersRAM.Z J hJ)
  let id := fun dst (a₀ : Fin n) => ((E dst).look a₀.val (0,Tape.empty _)).1
  let v := fun dst (a₀ : Fin n) => ChargedFrameWordsRAM.anchors a L (id dst a₀)
  let spec := (LinearCoverLiveSpectrumRAM.spectra s k).look j (Tape.empty ℂ)
  let tap := LinearCoverSpectrumRAM.firstMask J (LinearCoverLiveSpectrumRAM.label J hJ)
  let weight := P.look s 0
  have hY' := FreeRectangleCacheRead.occupied ha hq m f X norm P u.val g j b c u.isLt hg' hj hb hc
  dsimp only at hY'
  have hYat : Y=cacheAt L k m (L*a+1) f X norm P u.val (rank (live s k) (outside L k s) (2^s) g j b c) :=
    hY.trans (congrArg (cacheAt L k m (L*a+1) f X norm P u.val) hkey)
  obtain ⟨hp,ho,hValue⟩ := hY'
  let Y' := numberedCache ha k m f X s norm weight spec v id hp ho
  have hNumbered : Y=Y' := hYat.trans hValue
  have hSpecEq : spec=LinearCoverLiveSpectrumRAM.result J hJ := by
    change (LinearCoverLiveSpectrumRAM.spectra s k).look J.val (Tape.empty _) = _
    rw [Tape.look_of_lt _ _ (show J.val<(LinearCoverLiveSpectrumRAM.spectra s k).len from J.isLt)]
    simp only [LinearCoverLiveSpectrumRAM.spectra,dif_pos hJ]
  have hSpec : spec.len=n := by rw [hSpecEq]; rfl
  have hTap (a₀ : AdaptiveLinearCover.Bits (Fin ell)) : spec.look (FlatLabelConvolutionRAM.pack ell a₀) 0 =
      AdaptiveLinearCover.walsh tap a₀ / Fintype.card (AdaptiveLinearCover.Bits (Fin ell)) := by
    rw [hSpecEq]
    let K := LinearCoverSpectrumRAM.packed ell tap
    have he := (LinearCoverSpectrumRAM.prepare_ok ell K rfl).result
    change (LinearCoverSpectrumRAM.spectrum ell K).look _ _=_
    rw [←he]
    exact LinearCoverSpectrumRAM.prepare_hspec ell K rfl _ (fun x => LinearCoverSpectrumRAM.packed_read ell _ x 0) a₀
  have hId (dst) (a₀ : Fin n) : id dst a₀<W := by
    unfold W
    rw [hq]
    exact endpoint_bound L s k mask b c J hJ dst a₀
  have hs : s≤L := by have hh := u.isLt; dsimp [oddCount] at hh; unfold s; omega
  have hell : ell≤L*k := Nat.mul_le_mul_right _ hs
  have hN : n≤W := by
    unfold W
    rw [hq,←pow_mul]
    exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (hell.trans ((Nat.mul_le_mul_left L (Nat.le_succ k)).trans_eq (Nat.mul_comm ..)))
  have hNV : n*X≤W*X := Nat.mul_le_mul_right _ hN
  have hUseCap : W+3*(W*X)+rin+rout+2*(m+L*a+1)+m+L*k+X+10≤cap := hcap
  have hS : n+rin+X+2*(m+(L*a+1))+4≤cap := by omega
  have hD : n+rout+X+2*(m+(L*a+1))+4≤cap := by omega
  have hMix : FreeQueryMixingRAM.Enough ell n X rout m rin cap := by
    unfold FreeQueryMixingRAM.Enough
    change n+2*(n*X)+X*n+rin+ell+rout+m+X+6≤cap
    rw [Nat.mul_comm X n]
    omega
  have hShape : FreeRectangleCacheRAM.BundleShape m (L*a+1) f X n Y := by
    have hh := (FreePlanBankRAM.row_ok L a k m f X u.val i.val ha hq norm P u.isLt i.isLt).2.2
    change FreeRectangleCacheRAM.BundleShape m (L*a+1) f X n (FreePlanFragmentsRAM.atRow F u.val i.val)
    simp only [F,freeBank,FreePlanBankRAM.bank,FreePlanFragmentsRAM.atRow,FreePlanFragmentsRAM.atLayer,
      Tape.look_tab,if_pos u.isLt,if_pos i.isLt]
    exact hh
  have hMaps : FreeRectangleCacheRead.MapsOK m W X Y := by
    rw [hNumbered]
    exact FreeRectangleCacheRead.numbered_maps_ok ha k m f X s W norm weight spec v id hp ho
      (by rw [hX]; ring_nf) hSpec (hId false)
  have hLen : Y.2.2.2.1.len=n := by rw [hNumbered]; exact hSpec
  have hEll : Y.2.1.1.2.1.2=ell := by rw [hNumbered]; rfl
  have hF : G=(run FreeRectangleCacheRAM.fragment (Y,(rin,rout),R)).val := rfl
  let Out := (PreparedGradeBoundaryRAM.rectangle.run h (G.1,U)).val
  have hBill := FreeRectangleBill.cached h m (L*a+1) f X n rin rout W cap Y R U p
    hShape hMaps hX hU hS hD hLen (hEll.symm ▸ hMix) hRanks (hChild u i)
  refine ⟨?_,⟨rfl,hBill.time,hBill.bound,hBill.valid⟩⟩
  have hOut : Out=FreeRectangleBill.image h G.1.2.2 U := hBill.result
  have hG' : G=(run FreeRectangleCacheRAM.fragment (Y',(rin,rout),R)).val := by rw [hF,hNumbered]
  have hLabels : G.2=Y'.1 := by
    rw [hG']
    exact (FreeRectangleCacheRAM.fragment_from_cache Y' rin rout R).2
  let S (a₀ : Fin n) : Labels L a := ⟨id false a₀,hId false a₀⟩
  let D (a₀ : Fin n) : Labels L a := ⟨id true a₀,hId true a₀⟩
  let C (b₀ t₀ : Fin n) := (norm*(-weight))*tap ((FlatLabelConvolutionRAM.packEquiv ell).symm t₀+
    (FlatLabelConvolutionRAM.packEquiv ell).symm b₀)
  have hData (t₀ : Fin n) :
      RectangleBankAccumulationRAM.cell Out t₀.val r.val (address L a m f y).val =
        ∑ b₀, C b₀ t₀*((2:ℂ)^((L*a+2)*f)*sourceAction ha R U (D t₀) r.val y (S b₀)) := by
    rw [hOut,hG']
    exact FreeFrameNumberedAction.image ha norm weight spec v id hp ho h rin rout R U p cap hf hX hSpec hMix
      (by
        change ∀ q ∈ pieceWidths f (run FreeRectangleCacheRAM.fragment (Y',(rin,rout),R)).val.1, _
        rw [←hG']
        exact hChild u i) tap hTap t₀ r (fun j => hRanks j.val j.isLt r.val r.isLt) y
  have hTarget (t₀ : Fin n) : G.2.look t₀.val 0=(D t₀).val := by
    rw [hLabels]
    exact FreeRectangleCacheRead.destination_at ha k m f X s norm weight spec v id hp ho t₀
  have hLabelLength : G.2.len=n := by rw [hLabels]; rfl
  change lane h U label.val r.val (address L a m f y).val G=_
  unfold lane
  change (∑ j ∈ range G.2.len, if label.val=G.2.look j 0 then
    RectangleBankAccumulationRAM.cell Out j r.val (address L a m f y).val else 0)=_
  rw [hLabelLength,sum_range]
  simp_rw [hTarget,hData,show ∀ t₀ : Fin n, (label.val=(D t₀).val) = (label=D t₀) from
    fun t₀ => propext ⟨Fin.ext,congrArg Fin.val⟩]
  have hMatch :
      (∑ t₀, if label=D t₀ then ∑ b₀, C b₀ t₀*((2:ℂ)^((L*a+2)*f)*sourceAction ha R U (D t₀) r.val y (S b₀))
        else 0) =
      (∑ t₀, if label=D t₀ then ∑ b₀, C b₀ t₀*((2:ℂ)^((L*a+2)*f)*sourceAction ha R U label r.val y (S b₀))
        else 0) := by
    apply sum_congr rfl
    intro t₀ _
    by_cases he : label=D t₀
    · simp only [if_pos he]
      rw [←he]
    · simp only [if_neg he]
  rw [hMatch,CompiledBoundaryKernelRAM.local_coefficients]
  apply congrArg (applyCoefficients ha R U label r.val y)
  funext x
  unfold freeCoefficient
  apply sum_congr rfl
  intro b₀ _
  apply sum_congr rfl
  intro t₀ _
  let pos : LinearFreeCoverPencil.Positions L k := ⟨u,i,b₀,t₀⟩
  have hProd : (run ChargedPlanBankRAM.compile ((L,a),m,f)).val.1=P := by
    rw [(ChargedPlanBankRAM.compile_ok L a m f ha).result]
  have hFields := LinearFreeCoverPencil.cache_at ha hq m f X norm P u.val g j b c u.isLt hg' hj hb hc b₀ t₀
  dsimp only at hFields
  rw [←hYat] at hFields
  have hEntry := FreeRectangleCacheRead.physical_entry L a k m f X x.val label.val norm pos
  dsimp only [pos] at hEntry
  rw [hProd,←hY,hFields] at hEntry
  have hEq : ((S b₀,D t₀)=(x,label)) = ((id false b₀,id true t₀)=(x.val,label.val)) := by
    apply propext
    constructor
    · intro he
      exact congrArg (fun p : Labels L a × Labels L a => (p.1.val,p.2.val)) he
    · intro he
      exact Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))
  simp only [hEq]
  exact (hEntry tap hTap).symm

theorem lanes {L a k m f : ℕ} (ha : Even a) (hq : a+2=2^(k+1))
    (h : Handler ChildPort) (rin rout cap : ℕ) (R : Ranks.T) (U : Data) (p : ℕ → ℕ)
    (hf : 0 < f) (hcap : capRequired L a k m f rin rout≤cap)
    (hU : Rectangular ((a+2)^L) rin (V L a m f) U)
    (hRanks : ∀ j < m, ∀ r < rout, (R.look j (Tape.empty _)).look r 0≤rin)
    (hChild : ∀ (u : Fin (oddCount L)) (i : Fin (FreePlanBankRAM.rowCount L k (2*u.val+1))),
      ∀ w ∈ pieceWidths f (freeFragment (freeBank L a k m f) rin rout R u.val i.val).1,
        AtWidth h w (p w) cap) : FreeLanes (L:=L) (k:=k) (m:=m) (f:=f) ha h rin rout R U := by
  intro label r y u i
  exact (lane_and_bill ha hq h rin rout cap R U p hf hcap hU hRanks hChild label r y u i).1

theorem bill {L a k m f : ℕ} (ha : Even a) (hq : a+2=2^(k+1))
    (h : Handler ChildPort) (rin rout cap : ℕ) (R : Ranks.T) (U : Data) (p : ℕ → ℕ)
    (hf : 0 < f) (hr : 0 < rout) (hcap : capRequired L a k m f rin rout≤cap)
    (hU : Rectangular ((a+2)^L) rin (V L a m f) U)
    (hRanks : ∀ j < m, ∀ r < rout, (R.look j (Tape.empty _)).look r 0≤rin)
    (hChild : ∀ (u : Fin (oddCount L)) (i : Fin (FreePlanBankRAM.rowCount L k (2*u.val+1))),
      ∀ w ∈ pieceWidths f (freeFragment (freeBank L a k m f) rin rout R u.val i.val).1,
        AtWidth h w (p w) cap)
    (u : Fin (oddCount L)) (i : Fin (FreePlanBankRAM.rowCount L k (2*u.val+1))) :
    billed h U f cap p (freeFragment (freeBank L a k m f) rin rout R u.val i.val).1 :=
  (lane_and_bill ha hq h rin rout cap R U p hf hcap hU hRanks hChild
    ⟨0,pow_pos (by omega) _⟩ ⟨0,hr⟩ ((address L a m f).symm ⟨0,Nat.two_pow_pos _⟩) u i).2

/-- The compiled grade-bank image is the exact ranked physical query on
arbitrary input. The only handler assumptions are the charged Walsh width
and each free fragment's actual callback list. -/
theorem ranked_image {L a k t m f : ℕ} (ha : Even a) (hq : a+2=2^(k+1)) (hm : 2*t=m+1)
    (hM : 0 < m) (hf : 0 < f) (h : Handler ChildPort) (cap src dst : ℕ) (p : ℕ → ℕ)
    (hc : AtWidth h (f*(2*(L*a+2))) (p (f*(2*(L*a+2)))) cap)
    (hCap : capRequired L a k m f ((2*t).choose src) ((2*t).choose dst)≤cap)
    (U : Data) (hU : Rectangular ((a+2)^L) ((2*t).choose src) (V L a m f) U)
    (hChild : ∀ (u : Fin (oddCount L)) (i : Fin (FreePlanBankRAM.rowCount L k (2*u.val+1))),
      ∀ w ∈ pieceWidths f (freeFragment (freeBank L a k m f) ((2*t).choose src) ((2*t).choose dst)
        (LinearMiddleTraversalSetupRAM.rankTable (2*t) src dst) u.val i.val).1, AtWidth h w (p w) cap)
    (label : Labels L a) (r : Fin ((2*t).choose dst)) (y : Words L a m f) :
    let R := LinearMiddleTraversalSetupRAM.rankTable (2*t) src dst
    let B := (2*t).choose dst
    let P := GradeBoundaryPlanRAM.fragments L a m f ((2*t).choose src) B (V L a m f) ha R (freeBank L a k m f)
    RectangleBankAccumulationRAM.cell (EmittedGradeBankRAM.image h ((a+2)^L) B (V L a m f)
      (R.look m (Tape.empty _)) P U) label.val r.val (address L a m f y).val =
      PackedMiddleSemantics.rankedRow (PackedWalshGauge.physicalQuery (ChargedFrameKernel.aux L a) f hm)
        src dst U label.val r.val (address L a m f y) := by
  intro R B P
  have hr : ∀ j < m, ∀ r < B, (R.look j (Tape.empty _)).look r 0≤(2*t).choose src := by
    intro j hj i hi
    rw [show R=LinearMiddleTraversalSetupRAM.rankTable (2*t) src dst from rfl,
      PackedBoundaryReadout.rank_at (2*t) src dst j (by omega)]
    have hi' : i < (SparseMiddleGradesRAM.grade (2*t) dst).len := by
      rw [SparseMiddleGradesRAM.grade_len]
      exact hi
    rw [QueryGradeDirectoryRAM.ranks,Tape.look_tab,if_pos hi',←SparseMiddleGradesRAM.grade_len]
    exact SparseMiddleRoutingRAM.directory_le ..
  have hc' : V L a m f+(2*t).choose src+B+(a+2)^L+max m (2*ChargedPreparedPlanRAM.half L a m)+8≤cap := by
    have hMax : max m (2*ChargedPreparedPlanRAM.half L a m) ≤ m+2*(m+L*a+1) :=
      max_le (by omega) (by unfold ChargedPreparedPlanRAM.half; omega)
    unfold capRequired at hCap
    dsimp only [B] at *
    omega
  exact CompiledBoundaryKernelRAM.image_value ha hq hm hM hf h _ cap src dst hc hc' U hU.1
    (lanes ha hq h ((2*t).choose src) B cap R U p hf hCap hU hr hChild) label r y

end
end AdaptiveDFT.FreeGradeKernelRAM


