-- Prove2me | Definitions.hex_48.hex_a4.Def_DSubmissionAdaptiveNativeFreeRectangleCacheRead2
-- name    : DSubmissionAdaptiveNativeFreeRectangleCacheRead2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:13:19.199384+00:00
-- url     : https://prove2.me/theorems/48a4f7db-b25b-5417-8373-a49432d41354
-- title:
--   D module Submission.AdaptiveNative.FreeRectangleCacheRead
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_7a.hex_79.Def_DSubmissionAdaptiveNativeLinearFreeCoverPencil2
import Definitions.hex_12.hex_49.Def_DSubmissionAdaptiveNativeLinearFreeEndpointBanksRAM
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Read the signed chart tables at an occupied free descriptor -/

namespace AdaptiveDFT.FreeRectangleCacheRead
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open AdaptiveProductChart (Anchors)
open LinearFreeChartNumbering (Proper points)
open LinearFreeEndpointBanksRAM (Orthogonal Endpoint numberedEndpoint lookup endpointTape routeTape auxMap routeMap)
open ChargedFrameBanksRAM (words)
open LinearFreeCoverPencil (cacheAt)
open LinearFreeDescriptorsRAM (oddCount live outside rank)
open FreeRectangleCacheRAM (Result)
noncomputable section

def endpoints {L a n : ℕ} (ha : Even a) (v : Bool → Fin n → Anchors L a)
    (id : Bool → Fin n → ℕ) (hp : Proper L (a+2) (words (v true) (id true)))
    (ho : ∀ dst r, Orthogonal ha (words (v true) (id true)) hp dst (v dst r)) (dst : Bool) :
    Fin n → Endpoint L a (points L a (words (v true) (id true))).length dst :=
  fun r => numberedEndpoint ha (words (v true) (id true)) hp dst (v dst r) (ho dst r)

def numberedCache {L a n : ℕ} (ha : Even a) (k m f V s : ℕ) (norm weight : ℂ) (spec : Tape ℂ)
    (v : Bool → Fin n → Anchors L a) (id : Bool → Fin n → ℕ)
    (hp : Proper L (a+2) (words (v true) (id true)))
    (ho : ∀ dst r, Orthogonal ha (words (v true) (id true)) hp dst (v dst r)) : Result.T :=
  let B := LinearFreeChartSetupRAM.banks L (a+2) (words (v false) (id false)) (words (v true) (id true))
  let S := B.1
  let D := B.2
  let E := endpoints ha v id hp ho
  FreeRectangleCacheRAM.out m (L*a+1) f V s k norm weight spec S D
    ((endpointTape S false (auxMap ha m f (E false)),endpointTape D true (auxMap ha m f (E true))),
      routeTape m n (routeMap m f (E false)),routeTape m n (routeMap m f (E true)))

theorem numbered_value {L a n : ℕ} (ha : Even a) (m f V s : ℕ)
    (norm : ℂ) (P : Tape ℂ) (I : LinearFreeMembersRAM.Input.T)
    (v : Bool → Fin n → Anchors L a) (id : Bool → Fin n → ℕ)
    (hp : Proper L (a+2) (words (v true) (id true)))
    (ho : ∀ dst r, Orthogonal ha (words (v true) (id true)) hp dst (v dst r))
    (wp cp : ℕ) (hprep : (run LinearFreeChartSetupRAM.prepare I).OK
      (LinearFreeChartSetupRAM.banks L (a+2) (words (v false) (id false)) (words (v true) (id true))) wp cp) :
    let spec := I.2.1.2.look I.2.2.1.2 (Tape.empty ℂ)
    (run FreeRectangleCacheRAM.compile (FreeRectangleCacheRAM.packet m (L*a+1) f V s norm P I)).val =
      numberedCache ha I.1.2 m f V s norm (P.look s 0) spec v id hp ho := by
  intro spec
  let T := words (v true) (id true)
  let B := LinearFreeChartSetupRAM.banks L (a+2) (words (v false) (id false)) T
  let S := B.1
  let D := B.2
  let E := endpoints ha v id hp ho
  have hS (r : Fin S.len) : (lookup S r.val).2=((E false) r).plan :=
    congrArg Prod.snd (LinearFreeEndpointBanksRAM.numbered_read ha T hp false (v false) (id false) (ho false) r)
  have hD (r : Fin D.len) : (lookup D r.val).2=((E true) r).plan :=
    congrArg Prod.snd (LinearFreeEndpointBanksRAM.numbered_read ha T hp true (v true) (id true) (ho true) r)
  have hmaps := LinearFreeEndpointBanksRAM.physical_ok ha m f S D (E false) (E true) hS hD
  exact (FreeRectangleCacheRAM.compile_ok m (L*a+1) f V s norm P I S D _ _ _ _ _ hprep hmaps).result

/-- The actual cache record at a live descriptor is the pair of numbered
endpoint banks with their compiled auxiliary and alignment tables. -/
theorem occupied {L a k : ℕ} (ha : Even a) (hq : a+2=2^(k+1)) (m f V : ℕ) (norm : ℂ) (P : Tape ℂ)
    (u g j b c : ℕ) (hu : u<oddCount L) (hg : g<L.choose (2*u+1)) (hj : j < live (2*u+1) k)
    (hb : b<outside L k (2*u+1)) (hc : c<2^(2*u+1)) :
    let s := 2*u+1
    let key := rank (live s k) (outside L k s) (2^s) g j b c
    let Y := cacheAt L k m (L*a+1) f V norm P u key
    let J : Fin (AdaptiveLinearCondition.roundBudget (k+1) s) :=
      ⟨j,hj.trans_le (LinearFreeDescriptorsRAM.live_le s k)⟩
    let hJ := (LinearFreeDescriptorsRAM.lt_live_iff J).mp hj
    let mask := (SparseMiddleGradesRAM.grade L s).look g 0
    let E := fun dst => LinearFreeMembersRAM.endpoint dst (2^(k+1)) L mask b c (LinearFreeMembersRAM.Z J hJ)
    let id := fun dst (r : Fin (2^(s*k))) => ((E dst).look r.val (0,Tape.empty _)).1
    let v := fun dst (r : Fin (2^(s*k))) => ChargedFrameWordsRAM.anchors a L (id dst r)
    ∃ (hp : Proper L (a+2) (words (v true) (id true)))
      (ho : ∀ dst r, Orthogonal ha (words (v true) (id true)) hp dst (v dst r)),
      Y=numberedCache ha k m f V s norm (P.look s 0)
        ((LinearCoverLiveSpectrumRAM.spectra s k).look j (Tape.empty _)) v id hp ho := by
  intro s key Y J hJ mask E id v
  let X := LinearFreeDescriptorsRAM.output L k s
  let stage := (run LinearFreeDescriptorsRAM.compile (L,k)).val.look u LinearFreeDescriptorsRAM.Output.blank
  let I : LinearFreeMembersRAM.Input.T := ((L,k),stage.1,stage.2.look key LinearFreeDescriptorsRAM.Descriptor.blank)
  have hx : stage=X := by
    dsimp only [stage]
    rw [(LinearFreeDescriptorsRAM.compile_ok L k).result,LinearFreeDescriptorsRAM.family,Tape.look_tab,if_pos hu]
  have hkey : key<FreePlanBankRAM.rowCount L k s := LinearFreeDescriptorsRAM.rank_lt
    (G:=(SparseMiddleGradesRAM.grade L s).len) (by simpa [SparseMiddleGradesRAM.grade_len,s] using hg) hj hb hc
  have hrow : Y=(run FreeRectangleCacheRAM.compile (FreeRectangleCacheRAM.packet m (L*a+1) f V s norm P I)).val := by
    dsimp only [Y,cacheAt]
    rw [(FreePlanBankRAM.compile_ok L a k m f V ha hq norm P).result,FreePlanBankRAM.bank,Tape.look_tab,if_pos hu,
      Tape.look_tab,if_pos hkey]
    dsimp only [FreePlanBankRAM.row,I]
    rw [hx]
  obtain ⟨he,hp,hL,hR⟩ := LinearFreePrefixGeometry.occupied (L:=L) ha (show Odd s from ⟨u,rfl⟩) hq g j b c hg hj hc
  have hprep := FreeRectangleCacheRAM.charts_at L k u g j b c hu hg hj hb hc
  change (run LinearFreeChartSetupRAM.prepare I).OK (LinearFreeChartSetupRAM.banks L (2^(k+1)) (E false) (E true)) _ _ at hprep
  have hl : E false=words (v false) (id false) := he false
  have hr : E true=words (v true) (id true) := he true
  rw [←hq,hl,hr] at hprep
  have hdesc : stage.2.look key LinearFreeDescriptorsRAM.Descriptor.blank=((mask,j),b,c) :=
    LinearFreeDescriptorsRAM.compile_read L k u g j b c hu hg hj hb hc
  have hspec : I.2.1.2.look I.2.2.1.2 (Tape.empty ℂ)=(LinearCoverLiveSpectrumRAM.spectra s k).look j (Tape.empty _) := by
    change stage.1.2.look (stage.2.look key LinearFreeDescriptorsRAM.Descriptor.blank).1.2 _=_
    rw [hdesc,hx]; rfl
  have ho (dst : Bool) (r : Fin (2^(s*k))) : Orthogonal ha (words (v true) (id true)) hp dst (v dst r) := by
    cases dst
    · exact hL r
    · exact hR r
  refine ⟨hp,ho,?_⟩
  rw [hrow,numbered_value ha m f V s norm P I v id hp ho _ _ hprep,hspec]

def routeBank (Y : Result.T) (dst : Bool) : (a FreeQueryMixingRAM.Routes).T :=
  if dst then Y.2.2.2.2.2 else Y.2.2.2.2.1

section Numbered
variable {L a n : ℕ} (ha : Even a) (k m f V s : ℕ) (norm weight : ℂ) (spec : Tape ℂ)
  (v : Bool → Fin n → Anchors L a) (id : Bool → Fin n → ℕ)
  (hp : Proper L (a+2) (words (v true) (id true)))
  (ho : ∀ dst r, Orthogonal ha (words (v true) (id true)) hp dst (v dst r))

theorem auxiliary_at (dst : Bool) (r : Fin n) :
    let Y := numberedCache ha k m f V s norm weight spec v id hp ho
    let D := if dst then Y.2.2.1.2 else Y.2.2.1.1
    D.look r.val FreeRectangleEndpointsRAM.Descriptor.blank =
      (if dst then r.val else id false r,((endpoints ha v id hp ho dst) r).auxiliary ha m f) := by
  intro Y D
  cases dst
  · change (Tape.tab n _).look r.val _=_
    rw [Tape.look_tab,if_pos r.isLt]
    have hid := congrArg Prod.fst (LinearFreeEndpointBanksRAM.numbered_read ha (words (v true) (id true)) hp
      false (v false) (id false) (ho false) r)
    simp only [auxMap,dif_pos r.isLt]
    exact Prod.ext hid rfl
  · change (Tape.tab n _).look r.val _=_
    rw [Tape.look_tab,if_pos r.isLt]
    simp only [auxMap,dif_pos r.isLt]
    rfl

theorem destination_at (r : Fin n) :
    (numberedCache ha k m f V s norm weight spec v id hp ho).1.look r.val 0=id true r := by
  change (Tape.tab n _).look r.val 0=_
  rw [Tape.look_tab,if_pos r.isLt]
  exact congrArg Prod.fst (LinearFreeEndpointBanksRAM.numbered_read ha (words (v true) (id true)) hp
    true (v true) (id true) (ho true) r)

theorem route_at (dst : Bool) (j : Fin m) (r : Fin n) :
    let Y := numberedCache ha k m f V s norm weight spec v id hp ho
    ((routeBank Y dst).look j.val (Tape.empty _)).look r.val (Tape.empty _) =
      (((endpoints ha v id hp ho dst) r).shape m j.val).table f := by
  intro Y
  cases dst <;>
    change ((Tape.tab m (fun _ => Tape.tab n _)).look j.val _).look r.val _ = _ <;>
    rw [Tape.look_tab,if_pos j.isLt,Tape.look_tab,if_pos r.isLt,routeMap,dif_pos r.isLt]

end Numbered

/-- A one-lane impulse reads the same scalar mask coefficient used by
the occupied physical convolution. -/
theorem impulse (ell : ℕ) (spec : Tape ℂ) (mask : AdaptiveLinearCover.Bits (Fin ell) → ℂ)
    (hspec : ∀ u, spec.look (FlatLabelConvolutionRAM.pack ell u) 0 =
      AdaptiveLinearCover.walsh mask u / Fintype.card (AdaptiveLinearCover.Bits (Fin ell)))
    (x y : AdaptiveLinearCover.Bits (Fin ell)) :
    (run (FlatLabelConvolutionRAM.mix .left) ((ell,1),spec,
      Tape.tab (2^ell) (fun r => if r=FlatLabelConvolutionRAM.pack ell x then 1 else 0))).val.look
        (FlatLabelConvolutionRAM.pack ell y) 0 = mask (y+x) := by
  let X := Tape.tab (2^ell) (fun r => if r=FlatLabelConvolutionRAM.pack ell x then (1:ℂ) else 0)
  have hlen : X.len=2^ell*1 := Nat.mul_one _ |>.symm
  have h := FlatLabelConvolutionRAM.mix_convolution .left ell 1 spec X hlen mask hspec 0 (by decide) y
  simp only [Nat.mul_one,Nat.add_zero,AdaptiveLinearCover.convolution,X,Tape.look_tab,
    if_pos (FlatLabelConvolutionRAM.pack_lt ell _)] at h
  rw [h,Finset.sum_eq_single x]
  · simp
  · intro i _ hi
    have hne : FlatLabelConvolutionRAM.pack ell i≠FlatLabelConvolutionRAM.pack ell x :=
      fun e => hi ((FlatLabelConvolutionRAM.packEquiv ell).injective (Fin.ext e))
    rw [if_neg hne,mul_zero]
  · simp

open FreeRectangleEndpointsRAM (mapAt indexAt)

/-- Index guarantees for the arrays read by one emitted free plan. -/
structure MapsOK (m W V : ℕ) (Y : Result.T) : Prop where
  source :
    ∀ i < Y.2.2.1.1.len, indexAt false Y.2.2.1.1 i < W ∧ (mapAt Y.2.2.1.1 i).len=V
  destination :
    ∀ i < Y.2.2.1.2.len, indexAt true Y.2.2.1.2 i < Y.2.2.2.1.len ∧ (mapAt Y.2.2.1.2 i).len=V
  alignment : ∀ dst j, j < m →
    FreeQueryMixingRAM.Bounded Y.2.2.2.1.len V ((routeBank Y dst).look j (Tape.empty _))

theorem numbered_maps_ok {L a n : ℕ} (ha : Even a) (k m f V s W : ℕ) (norm weight : ℂ) (spec : Tape ℂ)
    (v : Bool → Fin n → Anchors L a) (id : Bool → Fin n → ℕ)
    (hp : Proper L (a+2) (words (v true) (id true)))
    (ho : ∀ dst r, Orthogonal ha (words (v true) (id true)) hp dst (v dst r))
    (hV : V=2^(f*(2*(m+L*a+1)))) (hSpec : spec.len=n)
    (hsource : ∀ r, id false r<W) :
    MapsOK m W V (numberedCache ha k m f V s norm weight spec v id hp ho) := by
  let Y := numberedCache ha k m f V s norm weight spec v id hp ho
  let E := endpoints ha v id hp ho
  have hl (dst : Bool) (r : Fin n) : ((E dst r).auxiliary ha m f).len=V := by
    rw [(E dst r).auxiliary_length,hV]
    rfl
  constructor
  · intro i hi
    let r : Fin n := ⟨i,hi⟩
    have read := auxiliary_at ha k m f V s norm weight spec v id hp ho false r
    change (Y.2.2.1.1.look i FreeRectangleEndpointsRAM.Descriptor.blank)=(id false r,(E false r).auxiliary ha m f) at read
    change (Y.2.2.1.1.look i FreeRectangleEndpointsRAM.Descriptor.blank).1<W ∧
      (Y.2.2.1.1.look i FreeRectangleEndpointsRAM.Descriptor.blank).2.len=V
    rw [read]
    exact ⟨hsource r,hl false r⟩
  · intro i hi
    let r : Fin n := ⟨i,hi⟩
    have read := auxiliary_at ha k m f V s norm weight spec v id hp ho true r
    change (Y.2.2.1.2.look i FreeRectangleEndpointsRAM.Descriptor.blank)=(i,(E true r).auxiliary ha m f) at read
    change i<spec.len ∧ (Y.2.2.1.2.look i FreeRectangleEndpointsRAM.Descriptor.blank).2.len=V
    rw [read,hSpec]
    exact ⟨r.isLt,hl true r⟩
  · intro dst j hj i hi x hx
    have hi' : i<n := hSpec ▸ (show i<spec.len from hi)
    let r : Fin n := ⟨i,hi'⟩
    let q : Fin m := ⟨j,hj⟩
    have read := route_at ha k m f V s norm weight spec v id hp ho dst q r
    let A := ((E dst r).shape m j).table f
    have hRead : ((routeBank Y dst).look j (Tape.empty _)).look i (Tape.empty _)=A := read
    have hLen : A.len=V := by
      rw [(E dst r).alignment_length m f j hj,hV]
      rfl
    change ((((routeBank Y dst).look j (Tape.empty _)).look i (Tape.empty _)).look x (0,0)).1<V
    rw [hRead]
    exact (((E dst r).alignment_valid m f j).1 x (hLen.symm ▸ hx)).1.trans_eq hLen

theorem occupied_maps_ok {L a k : ℕ} (ha : Even a) (hq : a+2=2^(k+1)) (m f : ℕ)
    (norm : ℂ) (P : Tape ℂ) (u g j b c : ℕ) (hu : u<oddCount L) (hg : g<L.choose (2*u+1))
    (hj : j < live (2*u+1) k) (hb : b<outside L k (2*u+1)) (hc : c<2^(2*u+1)) :
    let s := 2*u+1
    let key := rank (live s k) (outside L k s) (2^s) g j b c
    let V := 2^(f*(2*(m+L*a+1)))
    MapsOK m ((a+2)^L) V (cacheAt L k m (L*a+1) f V norm P u key) := by
  intro s key V
  let J : Fin (AdaptiveLinearCondition.roundBudget (k+1) s) :=
    ⟨j,hj.trans_le (LinearFreeDescriptorsRAM.live_le s k)⟩
  let hJ := (LinearFreeDescriptorsRAM.lt_live_iff J).mp hj
  let mask := (SparseMiddleGradesRAM.grade L s).look g 0
  let E := fun dst => LinearFreeMembersRAM.endpoint dst (2^(k+1)) L mask b c (LinearFreeMembersRAM.Z J hJ)
  let id := fun dst (r : Fin (2^(s*k))) => ((E dst).look r.val (0,Tape.empty _)).1
  let v := fun dst (r : Fin (2^(s*k))) => ChargedFrameWordsRAM.anchors a L (id dst r)
  obtain ⟨hp,ho,hY⟩ := occupied ha hq m f V norm P u g j b c hu hg hj hb hc
  dsimp only at hY
  rw [hY]
  have hSpec : ((LinearCoverLiveSpectrumRAM.spectra s k).look j (Tape.empty _)).len=2^(s*k) := by
    change ((LinearCoverLiveSpectrumRAM.spectra s k).look J.val (Tape.empty _)).len=_
    rw [Tape.look_of_lt _ _ (show J.val < (LinearCoverLiveSpectrumRAM.spectra s k).len from J.isLt)]
    simp only [LinearCoverLiveSpectrumRAM.spectra,dif_pos hJ]
    rfl
  have hsource (r : Fin (2^(s*k))) : id false r<(a+2)^L := by
    rw [hq]
    unfold id E LinearFreeMembersRAM.endpoint ChargedFrameWordsRAM.decoded
    rw [Tape.look_tab,if_pos (show r.val<(LinearFreeMembersRAM.ids false (2^(k+1)) L mask b c
      (LinearFreeMembersRAM.Z J hJ)).len from r.isLt),LinearFreeMembersRAM.ids,Tape.look_tab,
      if_pos (show r.val<(LinearFreeMembersRAM.Z J hJ).len from r.isLt)]
    exact LinearChargedMembersRAM.weave_lt _ _ _ _ _ (Nat.two_pow_pos _)
  exact numbered_maps_ok ha k m f V s ((a+2)^L) norm (P.look s 0) _ v id hp ho rfl hSpec hsource

theorem physical_entry (L a k m f V x y : ℕ) (norm : ℂ) (p : LinearFreeCoverPencil.Positions L k) :
    let ell := (2*p.1.val+1)*k
    let P := (run ChargedPlanBankRAM.compile ((L,a),m,f)).val.1
    let Y := cacheAt L k m (L*a+1) f V norm P p.1.val p.2.1.val
    let u := (FlatLabelConvolutionRAM.packEquiv ell).symm p.2.2.1
    let v := (FlatLabelConvolutionRAM.packEquiv ell).symm p.2.2.2
    let z := LinearFreeCoverPencil.fields Y p.2.2.1.val p.2.2.2.val
    ∀ mask : AdaptiveLinearCover.Bits (Fin ell) → ℂ,
      (∀ i, z.2.2.2.look (FlatLabelConvolutionRAM.pack ell i) 0 =
        AdaptiveLinearCover.walsh mask i / Fintype.card (AdaptiveLinearCover.Bits (Fin ell))) →
      LinearFreeCoverPencil.physicalValue L a k m f V norm x y p =
        if (z.1,z.2.1)=(x,y) then z.2.2.1*mask (v+u) else 0 := by
  intro ell P Y u v z mask hspec
  unfold LinearFreeCoverPencil.physicalValue LinearFreeCoverPencil.entryValue
  change (if (z.1,z.2.1)=(x,y) then z.2.2.1*(run (FlatLabelConvolutionRAM.mix .left)
    ((ell,1),z.2.2.2,Tape.tab (2^ell) (fun n => if n=p.2.2.1.val then 1 else 0))).val.look p.2.2.2.val 0 else 0) = _
  have hu : FlatLabelConvolutionRAM.pack ell u=p.2.2.1.val :=
    congrArg Fin.val ((FlatLabelConvolutionRAM.packEquiv ell).apply_symm_apply p.2.2.1)
  have hv : FlatLabelConvolutionRAM.pack ell v=p.2.2.2.val :=
    congrArg Fin.val ((FlatLabelConvolutionRAM.packEquiv ell).apply_symm_apply p.2.2.2)
  have h := impulse ell z.2.2.2 mask hspec u v
  rw [hu,hv] at h
  rw [h]

end
end AdaptiveDFT.FreeRectangleCacheRead


