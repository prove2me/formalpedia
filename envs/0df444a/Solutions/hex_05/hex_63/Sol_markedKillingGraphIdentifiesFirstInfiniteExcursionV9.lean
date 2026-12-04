-- Prove2me | solution 1 for markedKillingGraphIdentifiesFirstInfiniteExcursionV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T11:52:47.918931+00:00
-- url     : https://prove2.me/submissions/28b42e74-2b83-440d-b350-921754d68237

import Theorems.hex_9e.hex_b4.Thm_excursionSomeMeasurableEmbeddingV9
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.Data.Finset.Max
open MeasureTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem measurableFirstLethalAtomGraphFromRationalRacesV9
    (I : Set ExcursionMarkV2) (hI : MeasurableSet I)
    (D : Nat → Set ExcursionMarkV2) (hD : ∀ j, MeasurableSet (D j))
    (hSep : ∀ a b : ExcursionMarkV2, (∀ j, a ∈ D j ↔ b ∈ D j) → a = b)
    (v : Nat → NNReal) (hv : ∀ t : NNReal, ∀ l : WithTop NNReal,
      (t : WithTop NNReal) < l → ∃ k, t ≤ v k ∧ (v k : WithTop NNReal) < l) :
    let Good (N : Measure (NNReal × ExcursionMarkV2)) (l : WithTop NNReal) (J : Option ExcursionMarkV2) :=
      (∀ k, (v k : WithTop NNReal) < l ↔ N (Ioc 0 (v k) ×ˢ I) = 0) ∧
      (J = none ↔ l = ⊤) ∧
      (∀ j, J ∈ Option.some '' D j ↔ ∃ k, N (Ioc 0 (v k) ×ˢ (I ∩ D j)) ≠ 0 ∧
          N (Ioc 0 (v k) ×ˢ (I ∩ (D j)ᶜ)) = 0)
    MeasurableSet {z : Measure (NNReal × ExcursionMarkV2) × WithTop NNReal × Option ExcursionMarkV2 |
      Good z.1 z.2.1 z.2.2} ∧
      ∀ N l J l' J', Good N l J → Good N l' J' → l = l' ∧ J = J' := by
  classical
  dsimp only
  let X := Measure (NNReal × ExcursionMarkV2) × WithTop NNReal × Option ExcursionMarkV2
  have mIff (p q : X → Prop) (hp : MeasurableSet {z | p z}) (hq : MeasurableSet {z | q z}) :
      MeasurableSet {z | p z ↔ q z} := by
    have e : {z | p z ↔ q z} = ({z | p z} ∩ {z | q z}) ∪ ({z | p z}ᶜ ∩ {z | q z}ᶜ) := by
      ext z; simp only [mem_setOf_eq, mem_inter_iff, mem_union, mem_compl_iff]; tauto
    rw [e]
    exact (hp.inter hq).union (hp.compl.inter hq.compl)
  have mAll (p : Nat → X → Prop) (hp : ∀ n, MeasurableSet {z | p n z}) :
      MeasurableSet {z | ∀ n, p n z} := by
    simpa only [setOf_forall] using MeasurableSet.iInter hp
  have mAny (p : Nat → X → Prop) (hp : ∀ n, MeasurableSet {z | p n z}) :
      MeasurableSet {z | ∃ n, p n z} := by
    simpa only [setOf_exists] using MeasurableSet.iUnion hp
  have mT : Measurable (fun z : X => z.2.1) := measurable_fst.comp measurable_snd
  have mJ : Measurable (fun z : X => z.2.2) := measurable_snd.comp measurable_snd
  have mZ (t : NNReal) (B : Set ExcursionMarkV2) (hb : MeasurableSet B) :
      MeasurableSet {z : X | z.1 (Ioc 0 t ×ˢ B) = 0} :=
    ((Measure.measurable_coe (measurableSet_Ioc.prod hb)).comp measurable_fst) (measurableSet_singleton _)
  have mNone : MeasurableSet ({none} : Set (Option ExcursionMarkV2)) := by
    have e : ({none} : Set (Option ExcursionMarkV2)) =
        (Option.some '' (univ : Set ExcursionMarkV2))ᶜ := by ext a; cases a <;> simp
    rw [e]
    exact (excursionSomeMeasurableEmbeddingV9.measurableSet_image.mpr MeasurableSet.univ).compl
  constructor
  · refine MeasurableSet.inter (mAll _ (fun k => mIff _ _ (mT measurableSet_Ioi) (mZ _ _ hI)))
      (MeasurableSet.inter (mIff _ _ (mJ mNone) (mT (measurableSet_singleton ⊤))) ?_)
    exact mAll _ fun j => mIff _ _ (mJ (excursionSomeMeasurableEmbeddingV9.measurableSet_image.mpr (hD j)))
      (mAny _ fun k => (mZ (v k) _ (hI.inter (hD j))).compl.inter (mZ _ _ (hI.inter (hD j).compl)))
  · intro N l J l' J' h h'
    have cut (x y : WithTop NNReal) (hxy : ∀ k, (v k : WithTop NNReal) < x → (v k : WithTop NNReal) < y) : x ≤ y := by
      by_contra! hy
      have hy' : y ≠ ⊤ := ne_top_of_lt hy
      obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hy'
      obtain ⟨k,htk,hkx⟩ := hv t x (ht.trans_lt hy)
      exact (not_lt_of_ge (ht ▸ WithTop.coe_le_coe.mpr htk)) (hxy k hkx)
    have el := le_antisymm (cut l l' (fun k h0 => (h'.1 k).mpr ((h.1 k).mp h0)))
      (cut l' l (fun k h0 => (h.1 k).mpr ((h'.1 k).mp h0)))
    refine ⟨el,?_⟩
    have hn : J = none ↔ J' = none := h.2.1.trans (el ▸ h'.2.1.symm)
    have hc (j : Nat) : J ∈ Option.some '' D j ↔ J' ∈ Option.some '' D j :=
      (h.2.2 j).trans (h'.2.2 j).symm
    cases J with
    | none => exact (hn.mp rfl).symm
    | some a =>
      cases J' with
      | none => exact (hn.mpr rfl)
      | some b =>
        apply congrArg Option.some
        exact hSep a b (fun j => by simpa using hc j)


private theorem firstLocallyFiniteMarkDetectedByCountableRacesV9
    {E : Type} (S : Set (NNReal × E))
    (hf : ∀ t : NNReal, {a ∈ S | a.1 ≤ t}.Finite)
    (hi : ∀ a ∈ S, ∀ b ∈ S, a.1 = b.1 → a = b)
    (a : NNReal × E) (ha : a ∈ S) (hmin : ∀ b ∈ S, a.1 ≤ b.1)
    (v : Nat → NNReal) (hv : ∀ t : NNReal, ∀ l : WithTop NNReal, (t : WithTop NNReal) < l →
      ∃ k : Nat, t ≤ v k ∧ (v k : WithTop NNReal) < l) (B : Set E) :
    a.2 ∈ B ↔ ∃ k : Nat,
      (∃ b ∈ S, b.1 ≤ v k ∧ b.2 ∈ B) ∧
      ¬ (∃ b ∈ S, b.1 ≤ v k ∧ b.2 ∉ B) := by
  classical
  constructor
  · intro haB
    by_cases h : ∃ b ∈ S, b.2 ∉ B
    · obtain ⟨p,hp,hpB⟩ := h
      let W : Set (NNReal × E) := {b ∈ S | b.1 ≤ p.1 ∧ b.2 ∉ B}
      have hfW : W.Finite := (hf p.1).subset (fun b hb => ⟨hb.1,hb.2.1⟩)
      have hn : W.Nonempty := ⟨p,hp,le_rfl,hpB⟩
      have ex : ∃ x ∈ W, ∀ y ∈ W, x.1 ≤ y.1 := by
        have nW : hfW.toFinset.Nonempty := ⟨p,hfW.mem_toFinset.mpr ⟨hp,le_rfl,hpB⟩⟩
        simpa only [hfW.mem_toFinset] using hfW.toFinset.exists_min_image Prod.fst nW
      obtain ⟨c,hc,hl⟩ := ex
      have hlt : a.1 < c.1 := lt_of_le_of_ne (hmin c hc.1) (by
        intro he
        have e := hi a ha c hc.1 he
        exact hc.2.2 (e ▸ haB))
      obtain ⟨k,hak,hkc⟩ := hv a.1 (c.1 : WithTop NNReal) (WithTop.coe_lt_coe.mpr hlt)
      refine ⟨k,⟨a,ha,hak,haB⟩,?_⟩
      rintro ⟨b,hb,hbk,hbB⟩
      have hbc : b.1 < c.1 := hbk.trans_lt (WithTop.coe_lt_coe.mp hkc)
      exact (not_le_of_gt hbc) (hl b ⟨hb,hbc.le.trans hc.2.1,hbB⟩)
    · obtain ⟨k,hk,_⟩ := hv a.1 ⊤ (WithTop.coe_lt_top _)
      exact ⟨k,⟨a,ha,hk,haB⟩, fun ⟨b,hb,_,hB⟩ => h ⟨b,hb,hB⟩⟩
  · rintro ⟨k,⟨b,hb,hbtime,_⟩,hn⟩
    by_contra haB
    exact hn ⟨a,ha,(hmin b hb).trans hbtime,haB⟩


theorem solution
    (I : Set ExcursionMarkV2) (hI : MeasurableSet I)
    (D : Nat → Set ExcursionMarkV2) (hD : ∀ j, MeasurableSet (D j))
    (hSep : ∀ a b : ExcursionMarkV2, (∀ j, a ∈ D j ↔ b ∈ D j) → a = b)
    (v : Nat → NNReal) (hv : ∀ t : NNReal, ∀ l : WithTop NNReal,
      (t : WithTop NNReal) < l → ∃ k, t ≤ v k ∧ (v k : WithTop NNReal) < l)
    (N : Measure (NNReal × ExcursionMarkV2)) (A : Set (NNReal × ExcursionMarkV2))
    (hp : ∀ p ∈ A, 0 < p.1)
    (hi : ∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b)
    (hf : ∀ t : NNReal, {a ∈ A | a.2 ∈ I ∧ a.1 ≤ t}.Finite)
    (hN : N = Measure.sum (fun a : A => Measure.dirac a.val))
    (l : WithTop NNReal) (J : Option ExcursionMarkV2)
    (hT : ∀ k, (v k : WithTop NNReal) < l ↔ N (Ioc 0 (v k) ×ˢ I) = 0)
    (hJ : J = none ↔ l = ⊤)
    (hR : ∀ j, J ∈ Option.some '' D j ↔ ∃ k, N (Ioc 0 (v k) ×ˢ (I ∩ D j)) ≠ 0 ∧
          N (Ioc 0 (v k) ×ˢ (I ∩ (D j)ᶜ)) = 0) :
    if l = ⊤ then J = none ∧ ∀ a ∈ A, a.2 ∉ I
    else ∃ m : ExcursionMarkV2, J = some m ∧ (l.untopD 0,m) ∈ A ∧ m ∈ I ∧
      ∀ a ∈ A, a.2 ∈ I → l ≤ (a.1 : WithTop NNReal) := by
  classical
  let S := {a ∈ A | a.2 ∈ I}
  have h0 (t : NNReal) (B : Set ExcursionMarkV2) (hB : MeasurableSet B) :
      N (Ioc 0 t ×ˢ (I ∩ B)) = 0 ↔ ¬∃ a ∈ S, a.1 ≤ t ∧ a.2 ∈ B := by
    let U := Ioc 0 t ×ˢ (I ∩ B)
    have hu : MeasurableSet U := measurableSet_Ioc.prod (hI.inter hB)
    rw [hN,Measure.sum_apply _ hu,ENNReal.tsum_eq_zero]
    constructor
    · intro hall
      rintro ⟨a,⟨ha,haI⟩,hat,hab⟩
      have eq := hall (⟨a,ha⟩ : A)
      rw [Measure.dirac_apply' _ hu,Set.indicator_of_mem (show a ∈ U from ⟨⟨hp a ha,hat⟩,haI,hab⟩)] at eq
      exact one_ne_zero eq
    · intro h a
      have hn : a.val ∉ U := fun ha => h ⟨a.val,⟨a.prop,ha.2.1⟩,ha.1.2,ha.2.2⟩
      rw [Measure.dirac_apply' _ hu,Set.indicator_of_notMem hn]
  have h0u (t : NNReal) : N (Ioc 0 t ×ˢ I) = 0 ↔ ¬∃ a ∈ S, a.1 ≤ t := by
    simpa using h0 t univ MeasurableSet.univ
  have uniq := (measurableFirstLethalAtomGraphFromRationalRacesV9 I hI D hD hSep v hv).2
  by_cases hs : S.Nonempty
  · have fs (t : NNReal) : {a ∈ S | a.1 ≤ t}.Finite :=
      (hf t).subset (fun a ha => ⟨ha.1.1,ha.1.2,ha.2⟩)
    have is : ∀ a ∈ S, ∀ b ∈ S, a.1 = b.1 → a = b :=
      fun a ha b hb he => hi a ha.1 b hb.1 he
    obtain ⟨p,hpS⟩ := hs
    let W := {a ∈ S | a.1 ≤ p.1}
    have fw : W.Finite := fs p.1
    have ex : ∃ x ∈ W, ∀ y ∈ W, x.1 ≤ y.1 := by
      simpa only [fw.mem_toFinset] using fw.toFinset.exists_min_image Prod.fst (show fw.toFinset.Nonempty from ⟨p,fw.mem_toFinset.mpr ⟨hpS,le_rfl⟩⟩)
    obtain ⟨a,ha,hm⟩ := ex
    have hmin (b) (hb : b ∈ S) : a.1 ≤ b.1 := by
      by_cases hb' : b.1 ≤ p.1
      · exact hm b ⟨hb,hb'⟩
      · exact ha.2.trans (le_of_not_ge hb')
    have tgood (k : Nat) : (v k : WithTop NNReal) < (a.1 : WithTop NNReal) ↔
        N (Ioc 0 (v k) ×ˢ I) = 0 := by
      rw [WithTop.coe_lt_coe,h0u]
      exact ⟨fun h ⟨b,hb,hbt⟩ => (not_le_of_gt h) ((hmin b hb).trans hbt),
        fun hn => lt_of_not_ge (fun h => hn ⟨a,ha.1,h⟩)⟩
    have mGood (j : Nat) : some a.2 ∈ Option.some '' D j ↔ ∃ k, N (Ioc 0 (v k) ×ˢ (I ∩ D j)) ≠ 0 ∧
          N (Ioc 0 (v k) ×ˢ (I ∩ (D j)ᶜ)) = 0 := by
      have pos (t : NNReal) : N (Ioc 0 t ×ˢ (I ∩ D j)) ≠ 0 ↔ ∃ b ∈ S, b.1 ≤ t ∧ b.2 ∈ D j := by
        change (¬ N (Ioc 0 t ×ˢ (I ∩ D j)) = 0) ↔ _
        rw [h0 _ _ (hD j),not_not]
      have someB : Option.some a.2 ∈ Option.some '' D j ↔ a.2 ∈ D j := by simp
      simpa only [someB,pos,h0 _ _ (hD j).compl,mem_compl_iff] using
        firstLocallyFiniteMarkDetectedByCountableRacesV9 S fs is a ha.1 hmin v hv (D j)
    obtain ⟨eL,eJ⟩ := uniq N l J (a.1 : WithTop NNReal) (some a.2)
      ⟨hT,hJ,hR⟩ ⟨tgood,iff_of_false (by simp) WithTop.coe_ne_top,mGood⟩
    rw [eL,eJ,if_neg (WithTop.coe_ne_top)]
    exact ⟨a.2,rfl,ha.1.1,ha.1.2,fun b hb hbI => WithTop.coe_le_coe.mpr (hmin b ⟨hb,hbI⟩)⟩
  · have eS : S = ∅ := not_nonempty_iff_eq_empty.mp hs
    have tgood (k : Nat) : (v k : WithTop NNReal) < ⊤ ↔ N (Ioc 0 (v k) ×ˢ I) = 0 := by
      simp [h0u,eS]
      exact WithTop.coe_lt_top _
    have mgood (j : Nat) : none ∈ Option.some '' D j ↔ ∃ k, N (Ioc 0 (v k) ×ˢ (I ∩ D j)) ≠ 0 ∧
          N (Ioc 0 (v k) ×ˢ (I ∩ (D j)ᶜ)) = 0 := by
      simp [h0 _ _ (hD j),eS]
    obtain ⟨eL,eJ⟩ := uniq N l J ⊤ none ⟨hT,hJ,hR⟩ ⟨tgood,by simp,mgood⟩
    rw [eL,eJ,if_pos rfl]
    exact ⟨rfl,fun a ha haI => hs ⟨a,ha,haI⟩⟩
