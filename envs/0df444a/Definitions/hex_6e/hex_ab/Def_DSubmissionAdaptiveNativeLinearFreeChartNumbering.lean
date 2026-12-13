-- Prove2me | Definitions.hex_6e.hex_ab.Def_DSubmissionAdaptiveNativeLinearFreeChartNumbering
-- name    : DSubmissionAdaptiveNativeLinearFreeChartNumbering
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T20:13:34.914049+00:00
-- url     : https://prove2.me/theorems/6eab5c05-1717-5008-98f5-37f2b8d99a88
-- title:
--   D module Submission.AdaptiveNative.LinearFreeChartNumbering
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_ef.hex_70.Def_DSubmissionAdaptiveNativeLinearFreeChartSetupRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Canonical star numbering for target-projection chart plans

The rank of a retained coordinate/letter pair is its index in the numeric
star tape. Distinct anchors and omissions remove exactly the two special
letters in each coordinate. -/

namespace AdaptiveDFT.LinearFreeChartNumbering
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveProductChart (LocalTag Anchors)
open AdaptiveLabelFrames (Letter)
open AdaptiveLabelFrames.Preparation (letterWord)
open ChargedFrameWordsRAM (letterOf letterOf_exact)
open LinearFreeProjectionRAM (Words Row flags target first)
open LinearFreeChartTagsRAM (datum keep stars)
noncomputable section

def Proper (L q : ℕ) (T : Words.T) := ∀ i<L, (∃ j<q,j∈target T i) ∧ (∃ j<q,j∉target T i)
def anchor (L a : ℕ) (T : Words.T) (omitHead : Bool) : Anchors L a :=
  fun i => letterOf a (first (!omitHead) (flags (a+2) T i.val) (a+2))
abbrev rows (L q : ℕ) (T : Words.T) := LinearFreeProjectionRAM.result L q T
abbrev points (L a : ℕ) (T : Words.T) := stars (a+2) (rows L (a+2) T)

theorem datum_inj (q : ℕ) : Function.Injective (datum q) := by
  intro a b h
  have hd := congrArg Prod.fst h
  have hm := congrArg Prod.snd h
  change a/q=b/q at hd; change a%q=b%q at hm
  rw [←Nat.div_add_mod a q,←Nat.div_add_mod b q,hd,hm]

theorem list_mem (front : Bool) (q : ℕ) (R : Tape Row.T) (hq : 0<q) (i j : ℕ) :
    (i,j)∈LinearFreeChartTagsRAM.list front q R (R.len*q) ↔ i<R.len ∧ j<q ∧ keep front q R (q*i+j) := by
  simp only [LinearFreeChartTagsRAM.list,List.mem_map,List.mem_filter,List.mem_range]
  constructor
  · rintro ⟨k,⟨hk,hw⟩,hd⟩
    have hi : k/q=i := congrArg Prod.fst hd
    have hj : k%q=j := congrArg Prod.snd hd
    have he := Nat.div_add_mod k q
    rw [hi,hj] at he
    exact ⟨hi ▸ (Nat.div_lt_iff_lt_mul hq).2 hk,hj ▸ Nat.mod_lt _ hq,he ▸ hw⟩
  · rintro ⟨hi,hj,hw⟩
    have he := Nat.mul_le_mul_left q (Nat.succ_le_of_lt hi)
    rw [Nat.mul_succ,Nat.mul_comm q R.len] at he
    exact ⟨q*i+j,⟨by omega,hw⟩,by simp [datum,Nat.mul_add_div hq,Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj]⟩

theorem nodup (q : ℕ) (R : Tape Row.T) : (stars q R).Nodup := by
  have single (b : Bool) : (LinearFreeChartTagsRAM.list b q R (R.len*q)).Nodup :=
    List.Nodup.map (datum_inj q) ((List.nodup_range).filter _)
  rw [stars,List.nodup_append]
  refine ⟨single true,single false,?_⟩
  intro v h₁ w h₂ heq
  subst w
  simp only [LinearFreeChartTagsRAM.list,List.mem_map,List.mem_filter] at h₁ h₂
  obtain ⟨e,⟨_,he⟩,rfl⟩ := h₁
  obtain ⟨f,⟨_,hf⟩,he'⟩ := h₂
  obtain rfl := datum_inj q he'
  simp [keep] at he hf
  exact he.1 hf.1

theorem word_lt {a : ℕ} (z : Letter a) : letterWord z<a+2 := by
  rcases z with _|(_|j)
  · simp [letterWord]
  · simp [letterWord]
  · simp [letterWord]

theorem roundtrip {a : ℕ} (z : Letter a) : letterOf a (letterWord z)=z := by
  rcases z with _|(_|j)
  · simp [letterOf,letterWord]
  · simp [letterOf,letterWord]
  · simp [letterOf,letterWord,j.isLt]

theorem point_mem {L a : ℕ} (T : Words.T) (hp : Proper L (a+2) T) (i : Fin L) (j : ℕ) :
    (i.val,j)∈points L a T ↔ j<a+2 ∧ j≠letterWord (anchor L a T false i) ∧ j≠letterWord (anchor L a T true i) := by
  let q := a+2
  let R := rows L q T
  let A := first true (flags q T i.val) q
  let o := first false (flags q T i.val) q
  have hi : i.val<R.len := i.isLt
  obtain ⟨h₁,h₂⟩ := hp i i.isLt
  obtain ⟨ha,hA,_,ho,hO,_⟩ := LinearFreeProjectionRAM.chart_heads q T i h₁ h₂
  change A<q at ha; change o<q at ho
  change A∈target T i.val at hA; change o∉target T i.val at hO
  have aw : letterWord (anchor L a T false i)=A := letterOf_exact ha
  have ow : letterWord (anchor L a T true i)=o := letterOf_exact ho
  change (i.val,j)∈stars q R ↔ _
  rw [aw,ow,stars,List.mem_append,list_mem true q R (by dsimp [q]; omega),list_mem false q R (by dsimp [q]; omega)]
  by_cases hj : j<q
  · have hd : datum q (q*i.val+j)=(i.val,j) := by
      simp [datum,Nat.mul_add_div (by dsimp [q]; omega : 0<q),Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj]
    have hR : R.look i.val Row.blank=((A,o),flags q T i.val) := by
      rw [show R=LinearFreeProjectionRAM.result L q T from rfl,LinearFreeProjectionRAM.result,Tape.look_tab,if_pos i.isLt]
    by_cases hm : j∈target T i.val
    · have hne : j≠o := by rintro rfl; exact hO hm
      simp only [keep,hd,hR,LinearFreeProjectionRAM.flags_read q T _ _ hj]
      change _ ↔ j<q ∧ _
      simp [hm,hi,hj,hne]
    · have hne : j≠A := by rintro rfl; exact hm hA
      simp only [keep,hd,hR,LinearFreeProjectionRAM.flags_read q T _ _ hj]
      change _ ↔ j<q ∧ _
      simp [hm,hi,hj,hne]
  · change _ ↔ j<q ∧ _
    simp [hj]

theorem coord_lt {L a : ℕ} (T : Words.T) (z : ℕ×ℕ) (hz : z∈points L a T) : z.1<L := by
  rcases z with ⟨i,j⟩
  change (i,j)∈stars (a+2) (rows L (a+2) T) at hz
  rw [stars,List.mem_append,list_mem _ _ _ (by omega),list_mem _ _ _ (by omega)] at hz
  exact hz.elim (fun h => h.1) (fun h => h.1)

def star {L a : ℕ} (T : Words.T) (hp : Proper L (a+2) T) (z : {x // x∈points L a T}) :
    LocalTag (anchor L a T false) (anchor L a T true) := by
  let i : Fin L := ⟨z.val.1,coord_lt T z z.property⟩
  have hh := (point_mem T hp i z.val.2).mp z.property
  exact ⟨i,letterOf a z.val.2,
    fun he => hh.2.1 ((letterOf_exact hh.1).symm.trans (congrArg letterWord he)),
    fun he => hh.2.2 ((letterOf_exact hh.1).symm.trans (congrArg letterWord he))⟩

def ofStar {L a : ℕ} (T : Words.T) (hp : Proper L (a+2) T)
    (z : LocalTag (anchor L a T false) (anchor L a T true)) : {x // x∈points L a T} := by
  refine ⟨(z.1.val,letterWord z.2.val),(point_mem T hp z.1 _).mpr ⟨word_lt _,?_,?_⟩⟩
  · intro he
    exact z.2.property.1 (by simpa only [roundtrip] using congrArg (letterOf a) he)
  · intro he
    exact z.2.property.2 (by simpa only [roundtrip] using congrArg (letterOf a) he)

def starEquiv {L a : ℕ} (T : Words.T) (hp : Proper L (a+2) T) :
    {x // x∈points L a T} ≃ LocalTag (anchor L a T false) (anchor L a T true) where
  toFun := star T hp
  invFun := ofStar T hp
  left_inv z := by
    have h := (point_mem T hp ⟨z.val.1,coord_lt T z z.property⟩ z.val.2).mp z.property
    apply Subtype.ext; exact Prod.ext rfl (letterOf_exact h.1)
  right_inv z := by
    rcases z with ⟨i,j⟩
    apply Sigma.ext (by rfl)
    apply heq_of_eq
    exact Subtype.ext (roundtrip j.val)

def order {L a : ℕ} (T : Words.T) (hp : Proper L (a+2) T) :
    Fin (points L a T).length ≃ LocalTag (anchor L a T false) (anchor L a T true) :=
  ((nodup (a+2) (rows L (a+2) T)).getEquiv _).trans (starEquiv T hp)

theorem star_words {L a : ℕ} (T : Words.T) (hp : Proper L (a+2) T) :
    LinearFreeChartTagsRAM.tape (points L a T)=ExplicitChartRepresentative.chartTags (order T hp) := by
  apply Tape.ext_look (by rfl) (0,0)
  intro i hi
  let l := points L a T
  change i<l.length at hi
  let d : Fin l.length := ⟨i,hi⟩
  have h := (point_mem T hp ⟨(l.get d).1,coord_lt T _ (l.get_mem d)⟩ (l.get d).2).mp (l.get_mem d)
  rw [LinearFreeChartTagsRAM.tape,Tape.look_tab,if_pos hi,List.getElem?_eq_getElem hi,Tape.look_of_lt _ _ hi]
  exact Prod.ext rfl (letterOf_exact h.1).symm

theorem head_words {L a : ℕ} (T : Words.T) (hp : Proper L (a+2) T) (o : Bool) :
    LinearFreeChartSetupRAM.firsts (rows L (a+2) T) o=AdaptiveLabelFrames.Preparation.letters (anchor L a T o) := by
  apply Tape.ext_look (by rfl) 0
  intro i hi
  change i<L at hi
  obtain ⟨h₁,h₂⟩ := hp i hi
  obtain ⟨ha,_,_,ho,_,_⟩ := LinearFreeProjectionRAM.chart_heads (a+2) T i h₁ h₂
  rw [LinearFreeChartSetupRAM.firsts,Tape.look_tab,if_pos (show i<(rows L (a+2) T).len from hi),
    show (rows L (a+2) T).look i Row.blank = _ from (Tape.look_tab L _ i Row.blank).trans (if_pos hi),Tape.look_of_lt _ _ hi]
  cases o
  · exact (letterOf_exact ha).symm
  · exact (letterOf_exact ho).symm

open LinearCanonicalLabelRAM (Slot slotTag slotWord slotWords)
open LinearAuxiliaryNativeRAM (width)

theorem anchor_ne {L a : ℕ} (T : Words.T) (hp : Proper L (a+2) T) (i : Fin L) :
    anchor L a T false i≠anchor L a T true i := by
  obtain ⟨h₁,h₂⟩ := hp i i.isLt
  obtain ⟨ha,hA,_,ho,hO,_⟩ := LinearFreeProjectionRAM.chart_heads (a+2) T i h₁ h₂
  intro h
  have he := congrArg letterWord h
  change letterWord (letterOf a _) = letterWord (letterOf a _) at he
  simp only [Bool.not_false,Bool.not_true] at he
  rw [letterOf_exact ha,letterOf_exact ho] at he
  exact hO (he ▸ hA)

theorem dimension {L a : ℕ} (T : Words.T) (hp : Proper L (a+2) T) (ha : Even a) :
    (points L a T).length+2=width L a+1 := by
  have h := AdaptiveProductChart.dimension ha _ _ (anchor_ne T hp)
  have hd := Fintype.card_congr (order T hp)
  simp only [AdaptiveProductChart.Tag,Fintype.card_option] at h
  rw [Fintype.card_fin] at hd
  dsimp [width]; omega

def baseSlot (h i : ℕ) := if i=0 then 0 else if i=h then 1 else if i<h then i+1 else i
theorem baseSlot_lt {n h i : ℕ} (hh : h<n+2) (hi : i<n+2) : baseSlot h i<n+2 := by
  unfold baseSlot
  split_ifs <;> omega
theorem baseSlot_inj {h : ℕ} (hh : 0<h) : Function.Injective (baseSlot h) := by
  intro i j he
  unfold baseSlot at he
  split_ifs at he <;> omega

def decodeSlot {n : ℕ} (j : Fin (n+2)) : Slot n :=
  if h0 : j.val=0 then none else if h1 : j.val=1 then some none else some (some ⟨j.val-2,by have := j.isLt; omega⟩)

theorem slotWord_decode {n : ℕ} (j : Fin (n+2)) : slotWord (decodeSlot j) =j.val := by
  unfold decodeSlot
  split_ifs <;> simp_all [slotWord]
  omega

def rotateIndex {n : ℕ} (h : Fin (n+2)) (dst : Bool) (i : Fin (n+2)) := if dst then i+h else i
def draw {n : ℕ} (h : Fin (n+2)) (dst : Bool) (i : Fin (n+2)) : Slot n :=
  decodeSlot ⟨baseSlot h (rotateIndex h dst i).val,baseSlot_lt h.isLt (rotateIndex h dst i).isLt⟩

theorem draw_word {n : ℕ} (h : Fin (n+2)) (dst : Bool) (i : Fin (n+2)) :
    slotWord (draw h dst i) = LinearFreeChartTagsRAM.slot h (n+2) dst i := by
  rw [draw,slotWord_decode]
  cases dst <;> rfl

def drawEquiv {n : ℕ} (h : Fin (n+2)) (hh : 0<h.val) (dst : Bool) : Fin (n+2) ≃ Slot n :=
  Equiv.ofBijective (draw h dst) ((Fintype.bijective_iff_injective_and_card _).2 ⟨by
    intro i j he
    have hw := congrArg slotWord he
    simp only [draw,slotWord_decode] at hw
    have hr : rotateIndex h dst i=rotateIndex h dst j := Fin.ext (baseSlot_inj hh hw)
    cases dst
    · exact hr
    · exact add_right_cancel hr,
    by simp [Slot]⟩)

def cut {L a : ℕ} (T : Words.T) : Fin ((points L a T).length+2) :=
  ⟨LinearFreeChartTagsRAM.frontCount (a+2) (rows L (a+2) T),by
    unfold points stars LinearFreeChartTagsRAM.frontCount
    rw [List.length_append]; omega⟩

def slots {L a : ℕ} (T : Words.T) (hp : Proper L (a+2) T) (ha : Even a) (dst : Bool) :
    Fin (width L a+1) → Slot (points L a T).length :=
  fun i => draw (cut (L:=L) (a:=a) T) dst (Fin.cast (dimension T hp ha).symm i)

def basisOrder {L a : ℕ} (T : Words.T) (hp : Proper L (a+2) T) (ha : Even a) (dst : Bool) :
    Fin (width L a+1) ≃ AdaptiveProductChart.Tag (anchor L a T false) (anchor L a T true) :=
  ((finCongr (dimension T hp ha).symm).trans
    (drawEquiv (cut (L:=L) (a:=a) T) (by change 0<_+1; omega) dst)).trans (order T hp).optionCongr.optionCongr

theorem basisOrder_eq {L a : ℕ} (T : Words.T) (hp : Proper L (a+2) T) (ha : Even a) (dst : Bool)
    (i : Fin (width L a+1)) :
    slotTag (order T hp) (slots T hp ha dst i) =basisOrder T hp ha dst i := by
  change slotTag _ (slots T hp ha dst i)=((order T hp).optionCongr.optionCongr) (slots T hp ha dst i)
  rcases slots T hp ha dst i with _|(_|t) <;> rfl

theorem slot_words {L a : ℕ} (T : Words.T) (hp : Proper L (a+2) T) (ha : Even a) (dst : Bool) :
    Tape.tab ((points L a T).length+2) (LinearFreeChartTagsRAM.slot (cut (L:=L) (a:=a) T) ((points L a T).length+2) dst)
      =slotWords (slots T hp ha dst) := by
  have h := dimension T hp ha
  apply Tape.ext_look h 0
  intro i hi
  change i<(points L a T).length+2 at hi
  rw [Tape.look_tab,if_pos hi,Tape.look_of_lt _ _ (show i<width L a+1 by omega)]
  exact (draw_word (cut (L:=L) (a:=a) T) dst ⟨i,hi⟩).symm

/-- The actual chart-plan record is precisely the physical input accepted
by the canonical route and auxiliary chart compiler theorems. -/
theorem plan_physical {L a : ℕ} (T : Words.T) (hp : Proper L (a+2) T) (ha : Even a)
    (v : Anchors L a) (id : ℕ) (dst : Bool) :
    let G := LinearFreeChartSetupRAM.chartData L (a+2) T
    let h := if dst then width L a+1-(cut (L:=L) (a:=a) T).val else (cut (L:=L) (a:=a) T).val
    LinearFreeChartSetupRAM.plan a G dst (id,AdaptiveLabelFrames.Preparation.letters v) =
      (id,LinearAuxiliaryChartCompilerRAM.physical v (anchor L a T false) (anchor L a T true)
        (order T hp) (slots T hp ha dst) h) := by
  intro G h
  have hs := slot_words T hp ha dst
  cases dst <;> unfold LinearFreeChartSetupRAM.plan LinearAuxiliaryChartCompilerRAM.physical LinearCanonicalLabelRAM.physical <;>
    simp only [G,h,LinearFreeChartSetupRAM.chartData,LinearFreeChartTagsRAM.result,ite_false,ite_true,Bool.false_eq_true,
      head_words T hp,star_words T hp] <;>
    change (_,_) = (_,_) <;> rw [←hs] <;> first | rfl | (congr 2; rw [←dimension T hp ha]; rfl)


end
end AdaptiveDFT.LinearFreeChartNumbering


