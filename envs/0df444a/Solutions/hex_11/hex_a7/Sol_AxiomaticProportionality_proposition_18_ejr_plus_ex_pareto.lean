-- Prove2me | solution 1 for AxiomaticProportionality.proposition_18_ejr_plus_ex_pareto
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T14:09:08.226475+00:00
-- url     : https://prove2.me/submissions/7ac0991b-5733-493d-98d6-1b5c9ff7f783

import Definitions.hex_a8.hex_80.Def_AxiomaticProportionality_PartyList
import Definitions.hex_a6.hex_c0.Def_AxiomaticProportionality_Axioms
import Definitions.hex_d3.hex_a5.Def_AxiomaticProportionality_VariantNotions

import Theorems.hex_ec.hex_18.Thm_AxiomaticProportionality_proposition_1_party_list_coincide
import Theorems.hex_1b.hex_c9.Thm_AxiomaticProportionality_theorem_4_refines_ejr_plus
import Theorems.hex_f5.hex_46.Thm_AxiomaticProportionality_proposition_8_ejr_plus_natural_witness

open AxiomaticProportionality

private theorem large_nonempty (I : Instance) (l : ℕ) (hl : 1 ≤ l) {S : Finset (Fin I.n)}
    (hh : I.IsLarge l S) : S.Nonempty := by
  by_contra hn
  have hp := Nat.mul_pos hl I.n_pos
  unfold Instance.IsLarge at hh
  rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty, mul_zero] at hh
  omega

private theorem local_card {I J : Instance} {N : Finset (Fin I.n)} {T : Finset (Fin J.n)}
    {φ : Fin I.n → Fin J.n} (h : Set.BijOn φ (N : Set (Fin I.n)) (T : Set (Fin J.n))) :
    N.card = T.card := by
  simpa using h.ncard_eq

private theorem selected_renaming {I J : Instance} {N : Finset (Fin I.n)} {W U : Finset ℕ}
    (φ : Fin I.n → Fin J.n) (σ : ℕ → ℕ)
    (hi : Set.InjOn σ (I.relevant W N : Set ℕ))
    (hw : W.image σ = U)
    (he : ∀ j ∈ N, ∀ c ∈ I.relevant W N, (c ∈ I.A j ↔ σ c ∈ J.A (φ j))) (i) (hin : i ∈ N) :
    (I.A i ∩ W).image σ = J.A (φ i) ∩ U ∧
      (I.A i ∩ W).card = (J.A (φ i) ∩ U).card := by
  have hs : W ⊆ I.relevant W N := Finset.subset_union_left
  have hx : (I.A i ∩ W).image σ = J.A (φ i) ∩ U := by
    ext c
    constructor
    · intro h
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨ha, hw'⟩ := Finset.mem_inter.mp ha
      exact Finset.mem_inter.mpr ⟨(he i hin a (hs hw')).mp ha, hw ▸ Finset.mem_image_of_mem _ hw'⟩
    · intro h
      obtain ⟨ha, hU⟩ := Finset.mem_inter.mp h
      rw [← hw] at hU
      obtain ⟨a, ha', rfl⟩ := Finset.mem_image.mp hU
      exact Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨(he i hin a (hs ha')).mpr ha, ha'⟩)
  refine ⟨hx, ?_⟩
  rw [← hx, Finset.card_image_of_injOn]
  exact hi.mono (fun _ h => hs (Finset.mem_inter.mp h).2)

private theorem alternative {I J : Instance} {N : Finset (Fin I.n)}
    {W U : Finset ℕ} (φ : Fin I.n → Fin J.n) (σ : ℕ → ℕ)
    (hi : Set.InjOn σ (I.relevant W N : Set ℕ)) (hw : W.image σ = U)
    (he : ∀ j ∈ N, ∀ c ∈ I.relevant W N, (c ∈ I.A j ↔ σ c ∈ J.A (φ j)))
    (hU : J.IsCommittee U) (D : Finset ℕ) :
    ∃ B : Finset ℕ, B ⊆ J.C ∧ B.card ≤ D.card ∧ (Disjoint W D → Disjoint U B) ∧
      ∀ i ∈ N, (I.A i ∩ D).card ≤ (J.A (φ i) ∩ B).card := by
  let R := I.relevant W N
  let B := (D ∩ R).image σ
  have hs : W ⊆ R := Finset.subset_union_left
  refine ⟨B, ?_, Finset.card_image_le.trans (Finset.card_le_card Finset.inter_subset_left), ?_, ?_⟩
  · intro c hc
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hc
    rcases Finset.mem_union.mp (Finset.mem_inter.mp ha).2 with hm|hm
    · exact hU.1 (hw ▸ Finset.mem_image_of_mem σ hm)
    · obtain ⟨i,hin,ha'⟩ := Finset.mem_biUnion.mp hm
      exact J.A_subset _ ((he i hin a (Finset.mem_inter.mp ha).2).mp ha')
  · intro hd
    apply Finset.disjoint_left.mpr
    intro c hc hh
    rw [← hw] at hc
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨b,hb,heq⟩ := Finset.mem_image.mp hh
    have e : b = a := hi (Finset.mem_inter.mp hb).2 (hs ha) heq
    exact Finset.disjoint_left.mp hd (e.symm ▸ ha) (Finset.mem_inter.mp hb).1
  · intro i hin
    have hm : I.A i ∩ D ⊆ R := fun _ h =>
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hin,(Finset.mem_inter.mp h).1⟩)
    have hj : Set.InjOn σ (I.A i ∩ D : Finset ℕ) := hi.mono (fun _ h => hm h)
    rw [← Finset.card_image_of_injOn hj]
    apply Finset.card_le_card
    intro c hc
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨ha',hd⟩ := Finset.mem_inter.mp ha
    exact Finset.mem_inter.mpr ⟨(he i hin a (hm ha)).mp ha',
      Finset.mem_image_of_mem σ (Finset.mem_inter.mpr ⟨hd,hm ha⟩)⟩

private theorem epWitness : IsWitnessFunction EJRPlusExPareto wEJRPlusExPareto := by
  classical
  have h := proposition_8_ejr_plus_natural_witness.1.1
  refine ⟨?_,?_,?_⟩
  · intro I W hw hn
    rcases hn with hm|⟨he,_⟩
    · exact h.1 I W hw hm
    · have hi : (⟨0,I.n_pos⟩ : Fin I.n) ∈ (∅ : Finset (Fin I.n)) := he.symm ▸ Finset.mem_univ _
      exact Finset.notMem_empty _ hi
  · intro I W hw
    constructor
    · intro hh
      have hu := (h.2.1 I W hw).mp ⟨hh.1,hh.2.1⟩
      apply Set.eq_empty_of_forall_notMem
      rintro N (hn|⟨_,hn⟩)
      · rw [hu] at hn
        exact hn
      · exact hn hh.2.2
    · intro he
      have hz : wEJRPlus I W = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro N hn
        have hx : N ∈ wEJRPlusExPareto I W := Or.inl hn
        rw [he] at hx
        exact hx
      refine ⟨hw,((h.2.1 I W hw).mpr hz).2,?_⟩
      intro hn
      have hx : Finset.univ ∈ wEJRPlusExPareto I W := Or.inr ⟨rfl, fun he => he hn⟩
      rw [he] at hx
      exact hx
  · intro I J W U N T hsize hn hm
    rcases hn with hx|⟨rfl,hx⟩
    · exact Or.inl (h.2.2 I J W U N T hsize hx hm)
    obtain ⟨hk,_,hU,φ,σ,hj,hi,_,hw,he⟩ := hm
    have hT : T = Finset.univ := by
      apply Finset.eq_univ_of_card
      have hct : (Finset.univ : Finset (Fin I.n)).card = T.card := by simpa using hj.ncard_eq
      rw [← hct, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, hsize]
    apply Or.inr
    refine ⟨hT,?_⟩
    intro hp
    unfold Instance.ExPareto at hx
    obtain ⟨D,_,hkD,hd,hb⟩ := not_not.mp hx
    obtain ⟨B,hB,hcard,hdis,hA⟩ := alternative φ σ hi hw he hU D
    apply hp
    refine ⟨B,hB,hcard.trans (hk.symm ▸ hkD),hdis hd,?_⟩
    intro j
    have hj' : j ∈ T := by simp [hT]
    obtain ⟨i,hin,rfl⟩ := hj.surjOn hj'
    rw [← (selected_renaming φ σ hi hw he i hin).2]
    exact (hb i).trans_le (hA i hin)

private theorem epInd : IndividualDiscontentment EJRPlusExPareto wEJRPlusExPareto := by
  classical
  refine ⟨epWitness,?_⟩
  intro I W hw N hn j hj
  rcases hn with hx|⟨rfl,hx⟩
  · exact Or.inl (proposition_8_ejr_plus_natural_witness.2.2 I W hw N hx j hj)
  apply Or.inr
  refine ⟨rfl,?_⟩
  unfold Instance.ExPareto at hx
  obtain ⟨D,hD,hk,hd,hb⟩ := not_not.mp hx
  intro hp
  apply hp
  refine ⟨D,hD,hk,hd,?_⟩
  intro i
  simp only [Instance.copyBallot,Instance.withProfile]
  split
  · exact hb j
  · rename_i hn
    exact False.elim (hn (Finset.mem_univ _))

private theorem epLQ : LowerQuotaExtension EJRPlusExPareto := by
  intro I hp
  obtain ⟨h1,h2,h3,h4,h5⟩ := proposition_1_party_list_coincide I hp
  have he : I.LQ = EJRPlus I := h1.trans (h2.trans (h3.trans h4))
  rw [he]
  apply Set.Subset.antisymm
  · exact fun W hw => ⟨hw.1,hw.2.1⟩
  · intro W hw
    have hcore : W ∈ Core I := h5 ▸ hw
    refine ⟨hw.1,hw.2,?_⟩
    rintro ⟨D,hD,hk,_,ha⟩
    apply hcore.2
    refine ⟨Finset.univ,D,⟨⟨0,I.n_pos⟩,Finset.mem_univ _⟩,hD,?_,fun i _ => ha i⟩
    simpa using Nat.mul_le_mul_right I.n hk

private theorem epMono : Monotonicity EJRPlusExPareto := by
  intro I W hw A' hA hm
  have hh := theorem_4_refines_ejr_plus.2.2.1 I W ⟨hw.1,hw.2.1⟩ A' hA hm
  refine ⟨hh.1,hh.2,?_⟩
  rintro ⟨D,hD,hk,hd,hb⟩
  apply hw.2.2
  refine ⟨D,hD,hk,hd,?_⟩
  intro i
  have hi : (A' i ∩ W).card < (A' i ∩ D).card := hb i
  have hs : A' i ∩ D ⊆ I.A i ∩ D := by
    intro c hc
    obtain ⟨ha,he⟩ := Finset.mem_inter.mp hc
    have hn : c ∉ W := fun h => Finset.disjoint_left.mp hd h he
    refine Finset.mem_inter.mpr ⟨?_,he⟩
    by_contra hh'
    exact hn ((hm i).2 (Finset.mem_sdiff.mpr ⟨ha,hh'⟩))
  exact lt_of_le_of_lt (Finset.card_le_card (Finset.inter_subset_inter_right (hm i).1))
    (hi.trans_le (Finset.card_le_card hs))

private theorem epSwap : IndependenceOfApprovalSwaps EJRPlusExPareto := by
  intro I W hw A' hA hm
  have hh := theorem_4_refines_ejr_plus.2.2.2.2.1 I W ⟨hw.1,hw.2.1⟩ A' hA hm
  refine ⟨hh.1,hh.2,?_⟩
  rintro ⟨D,hD,hk,hd,hb⟩
  apply hw.2.2
  refine ⟨D,hD,hk,hd,?_⟩
  intro i
  have hi : (A' i ∩ W).card < (A' i ∩ D).card := hb i
  have hs : A' i ∩ D ⊆ I.A i ∩ D := by
    intro c hc
    obtain ⟨ha,he⟩ := Finset.mem_inter.mp hc
    have hn : c ∉ W := fun h => Finset.disjoint_left.mp hd h he
    refine Finset.mem_inter.mpr ⟨?_,he⟩
    have h' : c ∈ I.A i \ W := (hm i).1 ▸ (Finset.mem_sdiff.mpr ⟨ha,hn⟩ : c ∈ A' i \ W)
    exact (Finset.mem_sdiff.mp h').1
  rw [(hm i).2] at hi
  exact hi.trans_le (Finset.card_le_card hs)

private theorem unchanged_witness {f : ProportionalityNotion} {w : WitnessFn}
    (h : IsWitnessFunction f w) (I : Instance) (W : Finset ℕ) (hw : I.IsCommittee W)
    (N : Finset (Fin I.n)) (hn : N ∈ w I W)
    (A' : Fin I.n → Finset ℕ) (hA : ∀ i, A' i ⊆ I.C)
    (he : ∀ i ∈ N, A' i = I.A i) : W ∉ f (I.withProfile A' hA) := by
  let J := I.withProfile A' hA
  have hem : I.LocallyEmbeds J N W N W := by
    refine ⟨rfl,hw,hw,id,id,Set.bijOn_id _,Set.injOn_id _,?_,by simp,?_⟩
    · intro a ha
      rcases Finset.mem_union.mp ha with ha|ha
      · exact Finset.mem_union_left _ ha
      obtain ⟨i,hi,hm⟩ := Finset.mem_biUnion.mp ha
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,show a ∈ A' i by rwa [he i hi]⟩)
    · intro i hi a _
      change a ∈ I.A i ↔ a ∈ A' i
      rw [he i hi]
  have hh := h.2.2 I J W W N N rfl hn hem
  intro ha
  rw [(h.2.1 J W hw).mp ha] at hh
  exact hh

theorem solution :
    IsWitnessFunction EJRPlusExPareto wEJRPlusExPareto ∧
      IndividualDiscontentment EJRPlusExPareto wEJRPlusExPareto ∧
      LowerQuotaExtension EJRPlusExPareto ∧ Monotonicity EJRPlusExPareto ∧
      IndependenceOfApprovalSwaps EJRPlusExPareto ∧
      ¬∃ w : WitnessFn, CohesivenessBased EJRPlusExPareto w := by
  classical
  refine ⟨epWitness,epInd,epLQ,epMono,epSwap,?_⟩
  rintro ⟨w,hco⟩
  let I : Instance := ⟨5,by decide,{0,1,2,3,4,5},fun i =>
    if i.val = 0 then {3} else if i.val = 1 then {0,3,4} else
      if i.val = 2 then {0,3,5} else {0,4,5},
    fun _ => by split_ifs <;> decide,3,by decide,by decide⟩
  let W : Finset ℕ := {0,1,2}
  let D : Finset ℕ := {3,4,5}
  let z : Fin I.n := ⟨0,by decide⟩
  let y : Fin I.n := ⟨4,by decide⟩
  have he : W ∈ EJRPlus I := by
    refine ⟨⟨by decide,by decide⟩,?_⟩
    intro l hl hk c hc N hs hn
    have hm : ∀ c ∈ I.C \ W, (I.supporters c).card ≤ 3 := by decide
    have hle := (Finset.card_le_card hs).trans (hm c hc)
    change l * 5 ≤ 3 * N.card at hn
    have hx : ¬ N ⊆ {z} := fun hh => by
      have hq := Finset.card_le_card hh
      rw [Finset.card_singleton] at hq
      omega
    obtain ⟨j,hj,hjz⟩ := Finset.not_subset.mp hx
    have ha : ∀ j : Fin I.n, j ∉ ({z} : Finset _) → 1 ≤ (I.A j ∩ W).card := by decide
    exact ⟨j,hj,le_trans (by omega : l ≤ 1) (ha j hjz)⟩
  have hf : W ∉ EJRPlusExPareto I :=
    fun hh => hh.2.2 ⟨D,by decide,by decide,by decide,by decide⟩
  obtain ⟨N,hN⟩ := Set.nonempty_iff_ne_empty.mpr (mt (hco.1.2.1 I W he.1).mpr hf)
  obtain ⟨c,hc⟩ := hco.2 I W he.1 hf N hN
  have ho : ∃ i : Fin I.n, i ∉ N := by
    by_contra! hh
    have ha := (Finset.mem_sdiff.mp (hc z (hh z))).1
    have hb := (Finset.mem_sdiff.mp (hc y (hh y))).1
    exact Finset.disjoint_left.mp (by decide : Disjoint (I.A z) (I.A y)) ha hb
  obtain ⟨j,hj⟩ := ho
  let A' := fun i : Fin I.n => if i ∈ N then I.A i else ∅
  let hA : ∀ i, A' i ⊆ I.C := fun i => by by_cases hi : i ∈ N <;> simp [A',hi,I.A_subset]
  apply unchanged_witness hco.1 I W he.1 N hN A' hA (fun i hi => by simp [A',hi])
  have hr := theorem_4_refines_ejr_plus.2.2.2.1 I W he A' hA
    (fun i => by by_cases hi : i ∈ N <;> simp [A',hi])
  refine ⟨hr.1,hr.2,?_⟩
  rintro ⟨B,_,_,_,hb⟩
  have hbad : (A' j ∩ W).card < (A' j ∩ B).card := hb j
  simp [A',hj] at hbad
