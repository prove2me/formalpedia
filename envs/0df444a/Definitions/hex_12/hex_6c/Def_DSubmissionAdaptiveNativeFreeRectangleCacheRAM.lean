-- Prove2me | Definitions.hex_12.hex_6c.Def_DSubmissionAdaptiveNativeFreeRectangleCacheRAM
-- name    : DSubmissionAdaptiveNativeFreeRectangleCacheRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T20:28:16.309023+00:00
-- url     : https://prove2.me/theorems/126c3f1e-29f6-5b16-a24c-8e377173ece3
-- title:
--   D module Submission.AdaptiveNative.FreeRectangleCacheRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_12.hex_49.Def_DSubmissionAdaptiveNativeLinearFreeEndpointBanksRAM
import Definitions.hex_a0.hex_c8.Def_DSubmissionAdaptiveNativeFreePreparedPlanRAM
import Definitions.hex_ba.hex_59.Def_DSubmissionAdaptiveNativeLinearChargedCoefficientsRAM
import Definitions.hex_15.hex_00.Def_DSubmissionAdaptiveNativePreparedBoundaryAssemblyRAM
import Definitions.hex_91.hex_60.Def_DSubmissionAdaptiveNativePlannerBlankRAM
import Definitions.hex_ca.hex_23.Def_DSubmissionAdaptiveNativeLinearFreePrefixGeometry

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Cache the actual free charts, spectrum, and rectangle weight

The source and target charts are generated once from the same live
descriptor. The destination ID tape keeps the global label order for
incidence, while the destination executor sees local spectrum rows.
-/

namespace AdaptiveDFT.FreeRectangleCacheRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open LinearAuxiliaryMatrixRAM (seq pair tabulate)
open LinearFreeEndpointBanksRAM (Output)
open LinearFreeChartSetupRAM (Bank)
noncomputable section

abbrev Sizes := p (p w w) (p (p w w) w)
abbrev Scalars := LinearChargedCoefficientsRAM.Scalars
abbrev Meta := p Sizes (p (p sc Scalars) LinearFreeMembersRAM.Input)
abbrev Plans := LinearFreeChartSetupRAM.Output
abbrev Geometry := p Meta Plans
abbrev Ready := p Geometry Output
abbrev Result := p (a w) FreePreparedPlanRAM.Cache

def queriesOf (Y : Result.T) : ℕ := Y.2.1.1.1.1.2

/-- The query count and destination labels in a cache's physical header. -/
def Fits (m W : ℕ) (Y : Result.T) : Prop :=
  queriesOf Y=m ∧ ∀ i<Y.1.len, Y.1.look i 0<W

/-- Shape measured on the cached plans used by both traversal directions. -/
def BundleShape (m aux f V count : ℕ) (Y : Result.T) : Prop :=
  let X := Y.2.1.1
  X.1.1.1=m+aux ∧ X.1.1.2=m ∧ X.2.1.1=f ∧ X.2.2=V ∧
    0 < X.1.2.1 ∧ X.1.2.1≤aux ∧ 0 < X.1.2.2 ∧ X.1.2.2≤aux ∧
    Y.2.2.1.1.len=count ∧ Y.2.2.1.2.len=count

def fst {s u v : Ty} (c : Prog false s (p u v)) := c.comp (.atom .fst)
def snd {s u v : Ty} (c : Prog false s (p u v)) := c.comp (.atom .snd)
def get {s t : Ty} (c : Prog false s (a t)) (i : Prog false s w) := (c.fork i).comp (.atom .look)
def len {s t : Ty} (c : Prog false s (a t)) := c.comp (.atom .len)
def lit {s : Ty} (n : ℕ) : Prog false s w := .atom (.lit n)
def op {s : Ty} (o : NOp) (c d : Prog false s w) := (c.fork d).comp (.atom (.int o))

def packet (m aux f V s : ℕ) (norm : ℂ) (P : Tape ℂ) (I : LinearFreeMembersRAM.Input.T) : Meta.T :=
  (((m,aux),(f,V),s),(norm,P),I)

def input : Prog false Meta LinearFreeMembersRAM.Input := snd (.atom .snd)
def specs : Prog false Geometry LinearFreeEndpointBanksRAM.Dims :=
  let sizes := fst (.atom .fst)
  (fst sizes).fork (fst (fst (snd sizes)))
def packGeometry : Prog false Meta Geometry := (Code.atom .id).fork (input.comp LinearFreeChartSetupRAM.prepare)
def mapGeometry : Prog false Geometry Ready :=
  (Code.atom .id).fork ((specs.fork (.atom .snd)).comp LinearFreeEndpointBanksRAM.compile)
def control : Prog false Ready Meta := fst (.atom .fst)
def planWords : Prog false Ready Plans := snd (.atom .fst)
def s : Prog false Ready w := snd (snd (fst control))
def raw : Prog false Ready LinearFreeMembersRAM.Input := control.comp input
def spectra : Prog false Ready LinearCoverLiveSpectrumRAM.Spectra := snd (fst (snd raw))
def roundIndex : Prog false Ready w := snd (fst (snd (snd raw)))
def stored : Prog false Ready (a sc) := get spectra roundIndex
def h (dst : Bool) : Prog false Ready w :=
  let E := if dst then snd planWords else fst planWords
  snd (snd (get E (lit 0)))
def args : Prog false Ready FreePreparedPlanRAM.Dims :=
  let sz := fst control
  let m := fst (fst sz)
  let H := op .add m (snd (fst sz))
  let n := op .mul s (snd (fst raw))
  ((H.fork m).fork ((h false).fork (h true))).fork
    (((fst (fst (snd sz))).fork n).fork (snd (fst (snd sz))))
def scale : Prog false Ready sc :=
  let P := fst (snd control)
  let c := ((Code.atom (.cz .scalar)).fork (get (snd P) s)).comp (.atom (.sub .scalar))
  ((fst P).fork c).comp (.atom (.scale .scalar))
def cached : Prog false Ready FreePreparedPlanRAM.Cache :=
  (args.fork scale).fork ((fst (.atom .snd)).fork (stored.fork (snd (.atom .snd))))
def ids : Prog false Ready (a w) :=
  let D := snd planWords
  D.comp (.tab (.atom .len) (fst (get (.atom .fst) (.atom .snd))))

def emit : Prog false Ready Result := ids.fork cached

/-- Complete grade-independent free rectangle preparation. -/
def compile : Prog false Meta Result := packGeometry.comp (mapGeometry.comp emit)

def out (m aux f V s k : ℕ) (norm weight : ℂ) (spectrum : Tape ℂ)
    (S D : Bank.T) (M : Output.T) : Result.T :=
  (Tape.tab D.len fun i => (D.look i (Ty.p w LinearFreeChartSetupRAM.Plan).blank).1,
    FreePreparedPlanRAM.cache (m+aux) m
      (S.look 0 (Ty.p w LinearFreeChartSetupRAM.Plan).blank).2.2
      (D.look 0 (Ty.p w LinearFreeChartSetupRAM.Plan).blank).2.2 f (s*k) V
      (norm*(-weight)) M.1.1 M.1.2 spectrum M.2.1 M.2.2)

def emitCap (m aux s k n : ℕ) := m+aux+s*k+n+8
def emitWork (n : ℕ) := 40*(n+1)+650

set_option maxHeartbeats 2500000 in
theorem emit_ok (m aux f V s : ℕ) (norm : ℂ) (P : Tape ℂ) (I : LinearFreeMembersRAM.Input.T)
    (S D : Bank.T) (M : Output.T) :
    let k := I.1.2
    let j := I.2.2.1.2
    let spec := I.2.1.2.look j (Tape.empty ℂ)
    (run emit ((packet m aux f V s norm P I,S,D),M)).OK
      (out m aux f V s k norm (P.look s 0) spec S D M) (emitWork D.len) (emitCap m aux s k D.len) := by
  intro k j spec
  let U : Ready.T := ((packet m aux f V s norm P I,S,D),M)
  let C := emitCap m aux s k D.len
  have hc : D.len≤C := by unfold C emitCap; omega
  have hd : (run (snd planWords) U).OK D 5 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [planWords,snd,U,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hmeta : (run cached U).OK (out m aux f V s k norm (P.look s 0) spec S D M).2 600 C := by
    refine ⟨?_,?_,?_,?_⟩ <;>
      simp [cached,args,scale,stored,spectra,roundIndex,h,raw,control,planWords,fst,snd,get,op,lit,input,U,
        FreeRectangleCacheRAM.s,packet,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay,
        out,FreePreparedPlanRAM.cache,FreePreparedPlanRAM.dims,k,spec,j,Ty.blank]
    all_goals try dsimp only [C,emitCap,k]
    all_goals try omega
  have hsize : (run (.atom .len : Prog false Bank w) D).OK D.len 1 C := Bill.word_ok hc
  let index : Prog false (p Bank w) w := fst (get (.atom .fst) (.atom .snd))
  have hI (i : ℕ) (_ : i<D.len) : (run index (D,i)).OK (D.look i (Ty.p w LinearFreeChartSetupRAM.Plan).blank).1 9 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [index,get,fst,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hIds := seq hd (tabulate (.atom .len) index D D.len 1 9 C _ hc hsize hI)
  exact (pair hIds hmeta).mono (by unfold emitWork; omega) le_rfl

/-- Composition interface for the actual occupied descriptor and endpoint
bank proofs. Every block in the result is produced by one closed program. -/
theorem compile_ok (m aux f V s : ℕ) (norm : ℂ) (P : Tape ℂ) (I : LinearFreeMembersRAM.Input.T)
    (S D : Bank.T) (M : Output.T) (wp cp wb cb : ℕ)
    (hp : (run LinearFreeChartSetupRAM.prepare I).OK (S,D) wp cp)
    (hb : (run LinearFreeEndpointBanksRAM.compile (LinearFreeEndpointBanksRAM.dims m aux f,S,D)).OK M wb cb) :
    let spec := I.2.1.2.look I.2.2.1.2 (Tape.empty ℂ)
    (run compile (packet m aux f V s norm P I)).OK
      (out m aux f V s I.1.2 norm (P.look s 0) spec S D M)
      (wp+wb+emitWork D.len+60) (max cp (max cb (emitCap m aux s I.1.2 D.len))) := by
  intro spec
  let C := max cp (max cb (emitCap m aux s I.1.2 D.len))
  let U := packet m aux f V s norm P I
  let G : Geometry.T := (U,S,D)
  have hCp : cp≤C := le_max_left _ _
  have hCb : cb≤C := (le_max_left _ _).trans (le_max_right _ _)
  have hCe : emitCap m aux s I.1.2 D.len≤C := (le_max_right _ _).trans (le_max_right _ _)
  have hi : (run input U).OK I 3 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [input,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hG := pair (f:=(.atom .id : Prog false Meta Meta)) (x:=U) (Bill.one_ok U C) (seq hi (hp.mono le_rfl hCp))
  have hspec : (run specs G).OK (LinearFreeEndpointBanksRAM.dims m aux f) 25 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [specs,fst,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hg : (run (.atom .snd : Prog false Geometry Plans) G).OK (S,D) 1 C := Bill.one_ok _ _
  have hd := pair (f:=(.atom .id : Prog false Geometry Geometry)) (x:=G) (Bill.one_ok G C)
    (seq (pair hspec hg) (hb.mono le_rfl hCb))
  have he := (emit_ok m aux f V s norm P I S D M).mono le_rfl hCe
  exact (seq hG (seq hd he)).mono (by omega) le_rfl

open AdaptiveProductChart (Anchors)
open LinearFreeChartNumbering (Proper points)
open LinearFreeEndpointBanksRAM (Orthogonal numberedEndpoint lookup)
open ChargedFrameBanksRAM (words)

/-- Once the projection and orthogonality are known, the emitted chart
compiler yields both banks with the selected pivots, and the cache keeps
their exact maps and the spectrum read from the same occupied round. -/
theorem compile_numbered {L a n₁ n₂ : ℕ} (ha : Even a) (m f V s : ℕ) (norm : ℂ) (P : Tape ℂ)
    (I : LinearFreeMembersRAM.Input.T) (v₁ : Fin n₁ → Anchors L a) (v₂ : Fin n₂ → Anchors L a)
    (id₁ : Fin n₁ → ℕ) (id₂ : Fin n₂ → ℕ)
    (hp : Proper L (a+2) (words v₂ id₂))
    (ho₁ : ∀ i, Orthogonal ha (words v₂ id₂) hp false (v₁ i))
    (ho₂ : ∀ i, Orthogonal ha (words v₂ id₂) hp true (v₂ i))
    (wp cp : ℕ)
    (hPrep : (run LinearFreeChartSetupRAM.prepare I).OK
      (LinearFreeChartSetupRAM.banks L (a+2) (words v₁ id₁) (words v₂ id₂)) wp cp) :
    let k := I.1.2
    let S := (LinearFreeChartSetupRAM.banks L (a+2) (words v₁ id₁) (words v₂ id₂)).1
    let D := (LinearFreeChartSetupRAM.banks L (a+2) (words v₁ id₁) (words v₂ id₂)).2
    let d := LinearAuxiliaryNativeRAM.width L a
    let star := (points L a (words v₂ id₂)).length
    let spec := I.2.1.2.look I.2.2.1.2 (Tape.empty ℂ)
    ∃ maps : Output.T,
      (run compile (packet m d f V s norm P I)).OK
        (out m d f V s k norm (P.look s 0) spec S D maps)
        (wp+LinearFreeEndpointBanksRAM.fullWork L a star m f n₁ n₂+emitWork n₂+60)
        (max cp (max (LinearFreeEndpointBanksRAM.fullCap L a star m f n₁ n₂) (emitCap m d s k n₂))) ∧
      maps.1.1.len=n₁ ∧ maps.1.2.len=n₂ := by
  intro k S D d star spec
  let T := words v₂ id₂
  let ep₁ (i : Fin n₁) := numberedEndpoint ha T hp false (v₁ i) (ho₁ i)
  let ep₂ (i : Fin n₂) := numberedEndpoint ha T hp true (v₂ i) (ho₂ i)
  have h₁ (i : Fin S.len) : (lookup S i.val).2=(ep₁ i).plan :=
    congrArg Prod.snd (LinearFreeEndpointBanksRAM.numbered_read ha T hp false v₁ id₁ ho₁ i)
  have h₂ (i : Fin D.len) : (lookup D i.val).2=(ep₂ i).plan :=
    congrArg Prod.snd (LinearFreeEndpointBanksRAM.numbered_read ha T hp true v₂ id₂ ho₂ i)
  have hMaps := LinearFreeEndpointBanksRAM.physical_ok ha m f S D ep₁ ep₂ h₁ h₂
  exact ⟨_,compile_ok m d f V s norm P I S D _ wp cp _ _ hPrep hMaps,rfl,rfl⟩

open LinearFreeDescriptorsRAM (oddCount live outside rank)
open LinearFreeMembersRAM (endpoint Z)

/-- The chart arguments are produced from the occupied slot of the actual
closed cover planner, including the same family used to read the spectrum. -/
theorem charts_at (L k u g j fixed colour : ℕ) (hu : u<oddCount L)
    (hg : g<L.choose (2*u+1)) (hj : j<live (2*u+1) k)
    (hf : fixed<outside L k (2*u+1)) (hc : colour<2^(2*u+1)) :
    let s := 2*u+1
    let q := 2^(k+1)
    let layer := (run LinearFreeDescriptorsRAM.compile (L,k)).val.look u LinearFreeDescriptorsRAM.Output.blank
    let i := rank (live s k) (outside L k s) (2^s) g j fixed colour
    let jj : Fin (AdaptiveLinearCondition.roundBudget (k+1) s) := ⟨j,hj.trans_le (LinearFreeDescriptorsRAM.live_le s k)⟩
    let hjj := (LinearFreeDescriptorsRAM.lt_live_iff jj).1 hj
    let mask := (SparseMiddleGradesRAM.grade L s).look g 0
    let S := endpoint false q L mask fixed colour (Z jj hjj)
    let D := endpoint true q L mask fixed colour (Z jj hjj)
    (run LinearFreeChartSetupRAM.prepare ((L,k),layer.1,layer.2.look i LinearFreeDescriptorsRAM.Descriptor.blank)).OK
      (LinearFreeChartSetupRAM.banks L q S D) (LinearFreeChartSetupRAM.fullWork L s k) (LinearFreeChartSetupRAM.fullCap L s k) := by
  intro s q layer i jj hjj mask S D
  have hF : layer.1=(LinearCoverLiveSpectrumRAM.colours s k,LinearCoverLiveSpectrumRAM.spectra s k) := by
    dsimp only [layer]
    rw [(LinearFreeDescriptorsRAM.compile_ok L k).result,LinearFreeDescriptorsRAM.family,Tape.look_tab,if_pos hu]
    rfl
  have hi : layer.2.look i LinearFreeDescriptorsRAM.Descriptor.blank=((mask,j),fixed,colour) :=
    LinearFreeDescriptorsRAM.compile_read L k u g j fixed colour hu hg hj hf hc
  have hs : s≤L := by dsimp only [s,oddCount] at *; omega
  have hm : mask<2^L := SparseMiddleGradesRAM.grade_bound ..
  have hf' : fixed≤q^L := by
    have hfix : fixed<q^(L-s) := by
      simpa [q,LinearFreeDescriptorsRAM.outside,LinearFreeDescriptorsRAM.fixedBits,pow_mul] using hf
    exact hfix.le.trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) (Nat.sub_le ..))
  rw [hF,hi]
  exact LinearFreeChartSetupRAM.prepare_ok L mask fixed colour jj hjj hs hm hf' hc

/-- A live descriptor requires no supplied projection, pivot, or chart.
The RAM completes the cached free rectangle at its actual occupied slot. -/
theorem compile_occupied (L a k m f V u g j fixed colour : ℕ) (ha : Even a) (hq : a+2=2^(k+1))
    (norm : ℂ) (P : Tape ℂ) (hu : u<oddCount L) (hg : g<L.choose (2*u+1))
    (hj : j<live (2*u+1) k) (hf : fixed<outside L k (2*u+1)) (hc : colour<2^(2*u+1)) :
    let s := 2*u+1
    let n := 2^(s*k)
    let layer := (run LinearFreeDescriptorsRAM.compile (L,k)).val.look u LinearFreeDescriptorsRAM.Output.blank
    let i := rank (live s k) (outside L k s) (2^s) g j fixed colour
    let I : LinearFreeMembersRAM.Input.T := ((L,k),layer.1,layer.2.look i LinearFreeDescriptorsRAM.Descriptor.blank)
    let d := LinearAuxiliaryNativeRAM.width L a
    ∃ Y : Result.T, (run compile (packet m d f V s norm P I)).OK Y
      (LinearFreeChartSetupRAM.fullWork L s k+LinearFreeEndpointBanksRAM.fullWork L a (L*a) m f n n+emitWork n+60)
      (max (LinearFreeChartSetupRAM.fullCap L s k)
        (max (LinearFreeEndpointBanksRAM.fullCap L a (L*a) m f n n) (emitCap m d s k n))) ∧
      Fits m ((a+2)^L) Y ∧ BundleShape m d f V n Y := by
  intro s n layer i I d
  let jr : Fin (AdaptiveLinearCondition.roundBudget (k+1) s) := ⟨j,hj.trans_le (LinearFreeDescriptorsRAM.live_le s k)⟩
  let hjr := (LinearFreeDescriptorsRAM.lt_live_iff jr).1 hj
  let mask := (SparseMiddleGradesRAM.grade L s).look g 0
  let E := fun dst => endpoint dst (2^(k+1)) L mask fixed colour (Z jr hjr)
  let id := fun dst (r : Fin n) => ((E dst).look r.val (0,Tape.empty _)).1
  let v := fun dst (r : Fin n) => ChargedFrameWordsRAM.anchors a L (id dst r)
  have ho : Odd s := ⟨u,by unfold s; omega⟩
  have hG := LinearFreePrefixGeometry.occupied (L:=L) ha ho hq g j fixed colour hg hj hc
  obtain ⟨he,hp,h₁,h₂⟩ := hG
  have hPrep := charts_at L k u g j fixed colour hu hg hj hf hc
  change (run LinearFreeChartSetupRAM.prepare I).OK (LinearFreeChartSetupRAM.banks L (2^(k+1)) (E false) (E true)) _ _ at hPrep
  have hE₁ : E false=words (v false) (id false) := he false
  have hE₂ : E true=words (v true) (id true) := he true
  rw [←hq,hE₁,hE₂] at hPrep
  have hStar : (points L a (words (v true) (id true))).length=L*a := by
    have h := LinearFreeChartNumbering.dimension (words (v true) (id true)) hp ha
    change (points L a (words (v true) (id true))).length+2=L*a+1+1 at h
    omega
  obtain ⟨maps,hMaps,hSM,hDM⟩ := compile_numbered ha m f V s norm P I (v false) (v true)
    (id false) (id true) hp h₁ h₂ _ _ hPrep
  rw [hStar] at hMaps
  refine ⟨_,hMaps,⟨rfl,?_⟩,?_⟩
  · intro r hr
    change r<n at hr
    let D := (LinearFreeChartSetupRAM.banks L (a+2) (words (v false) (id false)) (words (v true) (id true))).2
    change (Tape.tab D.len (fun i => (D.look i (Ty.p w LinearFreeChartSetupRAM.Plan).blank).1)).look r 0 < _
    rw [Tape.look_tab,if_pos (show r<D.len from hr)]
    have hN := LinearFreeEndpointBanksRAM.numbered_read ha (words (v true) (id true)) hp true (v true) (id true) h₂ ⟨r,hr⟩
    change D.look r _ = _ at hN
    rw [hN,hq]
    change ((E true).look r (0,Tape.empty _)).1 < _
    unfold E endpoint ChargedFrameWordsRAM.decoded
    rw [Tape.look_tab,if_pos (show r<(LinearFreeMembersRAM.ids true (2^(k+1)) L mask fixed colour (Z jr hjr)).len from hr),
      LinearFreeMembersRAM.ids,Tape.look_tab,if_pos (show r<(Z jr hjr).len from hr)]
    exact LinearChargedMembersRAM.weave_lt _ _ _ _ _ (Nat.two_pow_pos _)
  let T := words (v true) (id true)
  let U := words (v false) (id false)
  let B := LinearFreeChartSetupRAM.banks L (a+2) U T
  let cut := LinearFreeChartNumbering.cut (L:=L) (a:=a) T
  have hc₁ : 0 < cut.val := by
    change 0 < _+1
    omega
  have hc₂ : cut.val<d+1 := by
    exact cut.isLt.trans_eq (LinearFreeChartNumbering.dimension T hp ha)
  have hs := congrArg (fun p : (Ty.p w LinearFreeChartSetupRAM.Plan).T => p.2.2)
    (LinearFreeEndpointBanksRAM.numbered_read ha T hp false (v false) (id false) h₁ ⟨0,Nat.two_pow_pos _⟩)
  have ht := congrArg (fun p : (Ty.p w LinearFreeChartSetupRAM.Plan).T => p.2.2)
    (LinearFreeEndpointBanksRAM.numbered_read ha T hp true (v true) (id true) h₂ ⟨0,Nat.two_pow_pos _⟩)
  change (B.1.look 0 _).2.2=cut.val at hs
  change (B.2.look 0 _).2.2=d+1-cut.val at ht
  refine ⟨rfl,rfl,rfl,rfl,?_,?_,?_,?_,hSM,hDM⟩
  · change 0 < (B.1.look 0 _).2.2
    exact hs ▸ hc₁
  · change (B.1.look 0 _).2.2≤d
    rw [hs]
    exact Nat.le_of_lt_succ hc₂
  · change 0 < (B.2.look 0 _).2.2
    rw [ht]
    exact Nat.sub_pos_of_lt hc₂
  · change (B.2.look 0 _).2.2≤d
    rw [ht]
    exact (Nat.sub_le_sub_left (Nat.succ_le_of_lt hc₁) _).trans_eq (Nat.add_sub_cancel d 1)

abbrev AtGrade := p Result (p (p w w) FreePreparedPlanRAM.Ranks)

def gradeArgs : Prog false AtGrade FreePreparedPlanRAM.Stage :=
  (snd (.atom .fst)).fork (.atom .snd)

/-- Emit the tagged free piece and the global destination IDs consumed by
the same incidence assembler as the charged family. -/
def fragment : Prog false AtGrade PreparedBoundaryAssemblyRAM.Fragment :=
  ((lit 1).fork ((PlannerBlankRAM.make ChargedRectangleBoundaryRAM.Plan).fork
    (gradeArgs.comp FreePreparedPlanRAM.emit))).fork (fst (.atom .fst))

theorem fragment_ok (H m hs hd f ell V rin rout : ℕ) (scale : ℂ)
    (S D : Tape FreeRectangleEndpointsRAM.Descriptor.T) (spec : Tape ℂ)
    (A B : (a FreeQueryMixingRAM.Routes).T) (labels : Tape ℕ) (R : FreePreparedPlanRAM.Ranks.T) :
    let g := FreePreparedPlanRAM.cache H m hs hd f ell V scale S D spec A B
    let Y := FreeRectangleBoundaryRAM.plan H m hs hd f rin rout ell V scale S D spec
      (FreePreparedPlanRAM.queries m R A B)
    (run fragment ((labels,g),(rin,rout),R)).OK
      ((1,ChargedRectangleBoundaryRAM.Plan.blank,Y),labels) (75*(m+1)+300) (m+1) := by
  intro g Y
  let U : AtGrade.T := ((labels,g),(rin,rout),R)
  let C := m+1
  have hA : (run gradeArgs U).OK (g,(rin,rout),R) 6 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [gradeArgs,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hE := (FreePreparedPlanRAM.emit_ok H m hs hd f ell V rin rout scale S D spec R A B).mono le_rfl (Nat.le_succ _)
  have hD := (PlannerBlankRAM.make_ok ChargedRectangleBoundaryRAM.Plan U).mono le_rfl (Nat.zero_le C)
  have hL : (run (lit 1 : Prog false AtGrade w) U).OK 1 1 C := Bill.word_ok (by unfold C; omega)
  have hI : (run (fst (.atom .fst) : Prog false AtGrade (a w)) U).OK labels 3 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  exact (pair (pair hL (pair hD (seq hA hE))) hI).mono
    (by norm_num [PlannerBlankRAM.work,ChargedRectangleBoundaryRAM.Plan,ChargedRectangleBoundaryRAM.OutputPlan]; omega) le_rfl

theorem fragment_from_cache (Y : Result.T) (rin rout : ℕ) (R : FreePreparedPlanRAM.Ranks.T) :
    let m := queriesOf Y
    let z := (run fragment (Y,(rin,rout),R)).val
    (run fragment (Y,(rin,rout),R)).OK z (75*(m+1)+300) (m+1) ∧ z.2=Y.1 := by
  obtain ⟨label,⟨⟨⟨⟨⟨H,m⟩,hs,hd⟩,⟨f,ell⟩,V⟩,scale⟩,⟨S,D⟩,spec,A,B⟩⟩ := Y
  let h := fragment_ok H m hs hd f ell V rin rout scale S D spec A B label R
  intro m' z
  have he := h.result
  change z=_ at he
  rw [he]
  exact ⟨h,rfl⟩

end
end AdaptiveDFT.FreeRectangleCacheRAM


