-- Prove2me | Definitions.hex_ca.hex_23.Def_DSubmissionAdaptiveNativeLinearFreePrefixGeometry
-- name    : DSubmissionAdaptiveNativeLinearFreePrefixGeometry
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T20:27:28.498655+00:00
-- url     : https://prove2.me/theorems/ca234d54-0697-5007-937c-3766544fa648
-- title:
--   D module Submission.AdaptiveNative.LinearFreePrefixGeometry
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_65.hex_6c.Def_DSubmissionAdaptiveNativeLinearFreeSourceOrthogonality

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Orthogonality of the actual numbered free chart prefixes -/
namespace AdaptiveDFT.LinearFreePrefixGeometry
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveLabelFrames (Letter Bit label gram dot unit)
open AdaptiveLabelFrames.Preparation (letterWord)
open AdaptiveProductChart (Anchors Tag LocalTag ProductSets frontTag physicalColumn targetSpan coordinates)
open LinearFreeProjectionRAM (Words target flags Row)
open LinearFreeChartNumbering (Proper anchor points order slots basisOrder basisOrder_eq cut rows)
open LinearFreeChartTagsRAM (list stars keep datum)
open LinearFreeEndpointBanksRAM (height Orthogonal)
open LinearAuxiliaryNativeRAM (width)
open LinearCanonicalLabelRAM (slotWord slotTag)
noncomputable section

def allowed {L a : ℕ} (T : Words.T) (i : Fin L) (z : Letter a) : Prop := letterWord z∈target T i.val
def sets (L a : ℕ) (T : Words.T) : ProductSets L a := by
  classical exact fun i => univ.filter (allowed T i)
theorem incl {L a : ℕ} (T : Words.T) (hp : Proper L (a+2) T) (i : Fin L) :
    anchor L a T false i∈sets L a T i ∧ anchor L a T true i∉sets L a T i := by
  obtain ⟨h₁,h₂⟩ := hp i i.isLt
  obtain ⟨ha,hA,_,ho,hO,_⟩ := LinearFreeProjectionRAM.chart_heads (a+2) T i h₁ h₂
  simp only [sets,mem_filter,mem_univ,true_and,allowed,anchor,Bool.not_false,Bool.not_true,
    ChargedFrameWordsRAM.letterOf_exact ha,ChargedFrameWordsRAM.letterOf_exact ho,hA,hO,not_false_eq_true,and_self]

abbrev frontList (L a : ℕ) (T : Words.T) := list true (a+2) (rows L (a+2) T) (L*(a+2))
abbrev backList (L a : ℕ) (T : Words.T) := list false (a+2) (rows L (a+2) T) (L*(a+2))
theorem classified {L a : ℕ} (T : Words.T) (f : Bool) {v : ℕ×ℕ}
    (hv : v∈list f (a+2) (rows L (a+2) T) (L*(a+2))) :
    (v.2∈target T v.1 ↔ f=true) := by
  simp only [list,List.mem_map,List.mem_filter,List.mem_range] at hv
  obtain ⟨k,⟨hk,hw⟩,rfl⟩ := hv
  let q := a+2
  have hq : 0<q := by dsimp [q]; omega
  have hi : k/q<L := (Nat.div_lt_iff_lt_mul hq).2 hk
  have hj : k%q<q := Nat.mod_lt _ hq
  have hr : (rows L q T).look (k/q) Row.blank=(_,flags q T (k/q)) := (Tape.look_tab _ _ _ _).trans (if_pos hi)
  change keep f q (rows L q T) k=true at hw
  change k%q∈target T (k/q) ↔ f=true
  unfold keep at hw
  cases f <;> dsimp only [datum] at hw <;> rw [hr,LinearFreeProjectionRAM.flags_read _ _ _ _ hj] at hw <;>
    by_cases hc : k%q∈target T (k/q) <;> simp_all

theorem ordered_star {L a : ℕ} (T : Words.T) (hp : Proper L (a+2) T) (i : Fin (points L a T).length) :
    allowed T (order T hp i).1 (order T hp i).2.val ↔ i.val<(frontList L a T).length := by
  let F : List (ℕ×ℕ) := frontList L a T
  let B : List (ℕ×ℕ) := backList L a T
  let z := ((order T hp i).1.val,letterWord (order T hp i).2.val)
  have he := congrArg (fun t : Tape (ℕ×ℕ) => t.look i.val (0,0)) (LinearFreeChartNumbering.star_words T hp)
  have hib : i.val<(F++B).length := i.isLt
  have hz : (F++B)[i.val]'hib=z := by
    change (LinearFreeChartTagsRAM.tape (points L a T)).look i.val (0,0)=
      (ExplicitChartRepresentative.chartTags (order T hp)).look i.val (0,0) at he
    rw [LinearFreeChartTagsRAM.tape,Tape.look_tab,if_pos i.isLt,List.getElem?_eq_getElem i.isLt,
      Tape.look_of_lt (ExplicitChartRepresentative.chartTags (order T hp)) _ i.isLt] at he
    exact he
  change z.2∈target T z.1 ↔ i.val<F.length
  by_cases hi : i.val<F.length
  · have hm : z∈F := by rw [←hz,List.getElem_append_left (as:=F) (bs:=B) hi]; exact List.getElem_mem _
    simp [hi,(classified T true hm).2 rfl]
  · have hm : z∈B := by rw [←hz,List.getElem_append_right (as:=F) (bs:=B) (Nat.le_of_not_gt hi)]; exact List.getElem_mem _
    have hn : z.2∉target T z.1 := fun h => Bool.noConfusion ((classified T false hm).1 h)
    simp [hi,hn]

def front {L a : ℕ} (T : Words.T) {A o : Anchors L a} : Tag A o → Prop
  | none => True
  | some none => False
  | some (some t) => allowed T t.1 t.2.val

theorem star_prefix {L a : ℕ} (ha : Even a) (T : Words.T) (hp : Proper L (a+2) T)
    (dst : Bool) (j : Fin (width L a+1)) (hj : j.val<height (L:=L) (a:=a) T dst) :
    front T (basisOrder T hp ha dst j) ↔ dst=false := by
  let F := (frontList L a T).length
  let n := (points L a T).length
  have hF : (cut (L:=L) (a:=a) T).val=F+1 := rfl
  have hd : n+2=width L a+1 := LinearFreeChartNumbering.dimension T hp ha
  have hjn : j.val<n+2 := hd.symm ▸ j.isLt
  have he := congrArg (fun X : Tape ℕ => X.look j.val 0) (LinearFreeChartNumbering.slot_words T hp ha dst)
  have hw : LinearFreeChartTagsRAM.slot (F+1) (n+2) dst j.val=slotWord (slots T hp ha dst j) := by
    rw [Tape.look_tab,if_pos hjn,Tape.look_of_lt _ _ j.isLt] at he
    exact he
  rw [←basisOrder_eq]
  cases dst with
  | false =>
    change j.val<(cut (L:=L) (a:=a) T).val at hj
    rw [hF] at hj
    have hlt : ¬j.val=F+1 := by omega
    simp only [LinearFreeChartTagsRAM.slot,Bool.false_eq_true,ite_false,hlt,hj,ite_true] at hw
    cases h : slots T hp ha false j with
    | none => simp [slotTag,front]
    | some s =>
      cases s with
      | none => rw [h] at hw; change (if j.val=0 then 0 else j.val+1)=1 at hw; split at hw <;> omega
      | some i =>
        rw [h] at hw; change (if j.val=0 then 0 else j.val+1)=i.val+2 at hw
        change (allowed T (order T hp i).1 (order T hp i).2.val ↔ _)
        exact iff_of_true ((ordered_star T hp i).2 (by change i.val<F; split at hw <;> omega)) rfl
  | true =>
    change j.val<width L a+1-(cut (L:=L) (a:=a) T).val at hj
    rw [hF] at hj
    have hlt : j.val+(F+1)<n+2 := by omega
    have h0 : j.val+(F+1)≠0 := by omega
    have hn : ¬j.val+(F+1)<F+1 := by omega
    simp only [LinearFreeChartTagsRAM.slot,ite_true,Nat.mod_eq_of_lt hlt,h0,ite_false,hn] at hw
    cases h : slots T hp ha true j with
    | none => rw [h] at hw; change (if j.val+(F+1)=F+1 then 1 else j.val+(F+1))=0 at hw; split at hw <;> omega
    | some s =>
      cases s with
      | none => simp [slotTag,front]
      | some i =>
        rw [h] at hw; change (if j.val+(F+1)=F+1 then 1 else j.val+(F+1))=i.val+2 at hw
        change (allowed T (order T hp i).1 (order T hp i).2.val ↔ _)
        apply iff_of_false _ (by decide)
        intro hA
        have hh := (ordered_star T hp i).1 hA
        change i.val<F at hh
        split at hw <;> omega

theorem front_tag {L a : ℕ} (T : Words.T) (A o : Anchors L a) (ho : ∀ i,o i∉sets L a T i)
    (t : Tag A o) : front T t ↔ ∃ z,frontTag (sets L a T) A o ho z=t := by
  constructor
  · intro ht
    rcases t with _|(_|⟨i,j⟩)
    · exact ⟨none,rfl⟩
    · exact False.elim ht
    · have hm : j.val∈sets L a T i := by simpa [sets,front] using ht
      exact ⟨some ⟨i,⟨j.val,mem_erase.mpr ⟨j.property.1,hm⟩⟩⟩,rfl⟩
  · rintro ⟨z,rfl⟩
    rcases z with _|⟨i,j⟩
    · trivial
    · have hm := (mem_erase.mp j.property).2
      simpa [frontTag,front,sets] using hm

/-- An odd-support source annihilates the full Cartesian target generator
when the source and target coset colours differ. This theorem transports
that fact to every occupied numeric prefix slot, including its base slot. -/
theorem source {L a : ℕ} (ha : Even a) (T : Words.T) (hp : Proper L (a+2) T) (v : Anchors L a)
    (hv : ∀ y : Anchors L a,(∀ i, allowed T i (y i)) → dot (gram (label v)) (label y)=0) :
    Orthogonal ha T hp false v := by
  classical
  let S := sets L a T
  let A := anchor L a T false
  let o := anchor L a T true
  have hA (i : Fin L) : A i∈S i := (incl T hp i).1
  have ho (i : Fin L) : o i∉S i := (incl T hp i).2
  let P := LinearAdaptedPivot.pairing (gram (label v))
  have hk : targetSpan S ≤ LinearMap.ker P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    exact hv y (fun i => (mem_filter.mp (hy i)).2)
  intro j hj
  let e := basisOrder T hp ha false
  obtain ⟨t,ht⟩ := (front_tag T A o ho (e j)).1 ((star_prefix ha T hp false j hj).2 rfl)
  have hx : physicalColumn A o (e j)∈targetSpan S := by
    rw [AdaptiveProductChart.target_span S A o hA ho]
    exact Submodule.subset_span ⟨t,congrArg (physicalColumn A o) ht⟩
  change dot (gram (label v)) (LinearCanonicalLabelRAM.numberedChart ha A o _ e (unit j))=0
  rw [LinearCanonicalLabelRAM.numbered_column]
  exact hk hx

theorem back_coordinates {L a : ℕ} (ha : Even a) (T : Words.T) (hp : Proper L (a+2) T)
    (v : Anchors L a) (hv : ∀ i,allowed T i (v i)) (t : Tag (anchor L a T false) (anchor L a T true))
    (hb : ¬front T t) : coordinates (anchor L a T false) (anchor L a T true) (label v) t=0 := by
  classical
  let S := sets L a T
  let A := anchor L a T false
  let o := anchor L a T true
  have hA (i : Fin L) : A i∈S i := (incl T hp i).1
  have ho (i : Fin L) : o i∉S i := (incl T hp i).2
  let C := AdaptiveProductChart.chart ha A o (LinearFreeChartNumbering.anchor_ne T hp)
  let P := (LinearMap.proj (R:=Bit) (φ:=fun _ : Tag A o => Bit) t).comp C.toLinearMap
  have hmem : label v∈targetSpan S := Submodule.subset_span ⟨v,fun i => mem_filter.mpr ⟨mem_univ _,hv i⟩,rfl⟩
  have hk : targetSpan S ≤ LinearMap.ker P := by
    rw [AdaptiveProductChart.target_span S A o hA ho]
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    let y := frontTag S A o ho z
    have hne : t≠y := by rintro rfl; exact hb ((front_tag T A o ho _).2 ⟨z,rfl⟩)
    change coordinates A o (physicalColumn A o y) t=0
    unfold physicalColumn
    rw [AdaptiveProductChart.coordinates_vector ha A o (LinearFreeChartNumbering.anchor_ne T hp)]
    exact if_neg hne
  exact hk hmem

/-- Every target label has zero primal coordinates at the rotated dual
prefix positions. The fixed canonical compiler identifies those coordinates
with the required pairings against dual endpoint columns. -/
theorem destination {L a : ℕ} (ha : Even a) (T : Words.T) (hp : Proper L (a+2) T) (v : Anchors L a)
    (hv : ∀ i,allowed T i (v i)) : Orthogonal ha T hp true v := by
  intro j hj
  let A := anchor L a T false
  let o := anchor L a T true
  let e := basisOrder T hp ha true
  let s := slots T hp ha true
  let ord := order T hp
  have hh := congrArg Prod.snd (LinearCanonicalLabelRAM.flat_coordinates ha v A o (LinearFreeChartNumbering.anchor_ne T hp)
    ord s e (basisOrder_eq T hp ha true) true j)
  change ((LinearCanonicalLabelRAM.flat ord s (coordinates A o (label v))).look j.val 0:Bit)=_ at hh
  refine hh.symm.trans ?_
  rw [Tape.look_of_lt _ _ j.isLt]
  change (((coordinates A o (label v) (slotTag ord (s j))).val:ℕ):Bit)=0
  rw [ZMod.natCast_zmod_val,basisOrder_eq]
  exact back_coordinates ha T hp v hv _ (fun h => Bool.noConfusion ((star_prefix ha T hp true j hj).1 h))

theorem allowed_member {L a H : ℕ} (v : Fin H → Anchors L a) (id : Fin H → ℕ) (j : Fin H) (i : Fin L) :
    allowed (ChargedFrameBanksRAM.words v id) i (v j i) := by
  apply mem_image.mpr
  refine ⟨j.val,mem_range.mpr j.isLt,?_⟩
  unfold LinearFreeProjectionRAM.entry
  rw [Tape.look_of_lt (ChargedFrameBanksRAM.words v id) _ j.isLt]
  change (AdaptiveLabelFrames.Preparation.letters (v j)).look i.val 0=_
  exact Tape.look_of_lt _ _ i.isLt

theorem destination_members {L a H : ℕ} (ha : Even a) (v : Fin H → Anchors L a) (id : Fin H → ℕ)
    (hp : Proper L (a+2) (ChargedFrameBanksRAM.words v id)) (j : Fin H) :
    Orthogonal ha (ChargedFrameBanksRAM.words v id) hp true (v j) :=
  destination ha _ hp (v j) (allowed_member v id j)

/-- The endpoint label decoded from the physical global ID of a destination
member satisfies the canonical pivot theorem's complete hypothesis. -/
theorem destination_decoded {L a : ℕ} (ha : Even a) (M : Tape ℕ)
    (hp : Proper L (a+2) (ChargedFrameWordsRAM.decoded (a+2) L M)) (j : Fin M.len) :
    Orthogonal ha (ChargedFrameWordsRAM.decoded (a+2) L M) hp true (ChargedFrameWordsRAM.anchors a L (M.look j 0)) := by
  apply destination
  intro i
  rw [ChargedFrameWordsRAM.decoded_words]
  exact allowed_member _ _ j i

open LinearFreeProjectionGeometry (members Round)
open LinearFreeSourceOrthogonality (decoded)
open LinearCoverLiveSpectrumRAM (active)
open LinearChargedMembersRAM (fixedCount)
open AdaptiveLinearCover (Bits)
open LinearFreeMembersRAM (endpoint Z)

/-- Complete physical orthogonality for either side of an active odd
support. All proofs concern the same bits as the numeric scan. -/
theorem live {L a s k : ℕ} (ha : Even a) (j : Round s k) (hj : (active j).Nonempty) (mask fixed : ℕ)
    (hm : fixedCount mask L=s) (hs : Odd s) (c : Bits (Fin s)) (hq : a+2=2^(k+1))
    (hp : Proper L (a+2) (members j hj L mask fixed c true)) (dst : Bool) (r : ℕ) (hr : r<2^(s*k)) :
    Orthogonal ha (members j hj L mask fixed c true) hp dst (decoded a L (members j hj L mask fixed c dst) r) := by
  cases dst with
  | false =>
    exact source ha _ hp _ (LinearFreeSourceOrthogonality.source_product ha j hj mask fixed hm hs c hq r hr)
  | true =>
    apply destination ha _ hp
    intro i
    unfold allowed
    rw [LinearFreeSourceOrthogonality.decoded_entry j hj mask fixed c true hq r hr i]
    exact mem_image.mpr ⟨r,mem_range.mpr hr,rfl⟩

theorem transport {L a : ℕ} {ha : Even a} {T U : Words.T} {dst : Bool} {v : Anchors L a}
    (he : T=U) (hp : Proper L (a+2) T) (ho : Orthogonal ha T hp dst v) :
    Orthogonal ha U (he ▸ hp) dst v := by subst U; exact ho

/-- The checked descriptor compiler's actual global label tapes have a
typed representation, proper projections, and both valid adapted prefix
conditions. These are all geometric input proofs of the cache assembler. -/
theorem occupied {L a s k : ℕ} (ha : Even a) (hs : Odd s) (hq : a+2=2^(k+1)) (g j fixed colour : ℕ)
    (hg : g<L.choose s) (hj : j<LinearFreeDescriptorsRAM.live s k) (hc : colour<2^s) :
    let jr : Round s k := ⟨j,hj.trans_le (LinearFreeDescriptorsRAM.live_le s k)⟩
    let hjr := (LinearFreeDescriptorsRAM.lt_live_iff jr).1 hj
    let mask := (SparseMiddleGradesRAM.grade L s).look g 0
    let E := fun dst => endpoint dst (2^(k+1)) L mask fixed colour (Z jr hjr)
    let H := 2^(s*k)
    let id := fun dst (r : Fin H) => ((E dst).look r.val (0,Tape.empty _)).1
    let v := fun dst (r : Fin H) => ChargedFrameWordsRAM.anchors a L (id dst r)
    let W := fun dst => ChargedFrameBanksRAM.words (v dst) (id dst)
    (∀ dst,E dst=W dst) ∧ ∃ hp : Proper L (a+2) (W true),
      (∀ r, Orthogonal ha (W true) hp false (v false r)) ∧
      (∀ r, Orthogonal ha (W true) hp true (v true r)) := by
  intro jr hjr mask E H id v W
  obtain ⟨c,hw⟩ := (FlatLabelConvolutionRAM.packEquiv s).surjective ⟨colour,hc⟩
  have hword : FlatLabelConvolutionRAM.pack s c=colour := congrArg Fin.val hw
  have eSide (dst : Bool) : members jr hjr L mask fixed c dst=E dst := by
    simp only [members,E,hword]
  have read (dst : Bool) (r : Fin H) : (E dst).look r.val (0,Tape.empty _)=
      (id dst r,AdaptiveLabelFrames.Preparation.letters (v dst r)) := by
    change (E dst).look r.val (0,Tape.empty _)=
      (((E dst).look r.val (0,Tape.empty _)).1,AdaptiveLabelFrames.Preparation.letters (decoded a L (E dst) r.val))
    rw [←eSide dst]; exact LinearFreeSourceOrthogonality.decoded_record jr hjr mask fixed c dst hq r r.isLt
  have hW (dst : Bool) : E dst=W dst := by
    apply Tape.ext_look (show (E dst).len=(W dst).len by rfl) (0,Tape.empty _)
    intro r hr
    have rr : r<H := hr
    rw [read dst ⟨r,rr⟩,Tape.look_of_lt (W dst) _ rr]
    rfl
  have hp : Proper L (a+2) (members jr hjr L mask fixed c true) := by
    rw [hq]; exact LinearFreeProjectionGeometry.proper jr hjr L mask fixed (LinearFreeProjectionGeometry.mask_count L s g hg) c
  let eqT := (eSide true).trans (hW true)
  refine ⟨hW,eqT ▸ hp,?_⟩
  have h (dst : Bool) (r : Fin H) : Orthogonal ha (W true) (eqT ▸ hp) dst (v dst r) := by
    have hRaw := live ha jr hjr mask fixed (LinearFreeProjectionGeometry.mask_count L s g hg) hs c hq hp dst r.val r.isLt
    have hSource : decoded a L (members jr hjr L mask fixed c dst) r.val=v dst r :=
      congrArg (fun X => decoded a L X r.val) (eSide dst)
    rw [hSource] at hRaw
    exact transport eqT hp hRaw
  exact ⟨h false,h true⟩



end
end AdaptiveDFT.LinearFreePrefixGeometry


