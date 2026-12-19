-- Prove2me | solution 1 for AxiomaticProportionality.proposition_39_priceability_profile
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T14:28:49.306394+00:00
-- url     : https://prove2.me/submissions/38da057f-55c0-4d8e-b7e5-98eea02856eb

import Definitions.hex_a8.hex_80.Def_AxiomaticProportionality_PartyList
import Definitions.hex_a6.hex_c0.Def_AxiomaticProportionality_Axioms
import Definitions.hex_ca.hex_19.Def_AxiomaticProportionality_FullNotions

import Theorems.hex_0e.hex_2f.Thm_AxiomaticProportionality_lemma_9_witness_based_axioms

open AxiomaticProportionality


set_option maxHeartbeats 2600000

private theorem in_support (I : Instance) (c : ℕ) (i : Fin I.n) :
    i ∈ I.supporters c ↔ c ∈ I.A i :=
  ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

private theorem party_group (I : Instance) (hp : I.IsPartyList) (i : Fin I.n) {c : ℕ}
    (hc : c ∈ I.A i) : I.supporters c = I.partyVoters i := by
  obtain ⟨P, _, hd, _, ha⟩ := hp
  ext j
  simp only [Instance.supporters, Instance.partyVoters, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hj
    by_contra hn
    have hdis : Disjoint (I.A j) (I.A i) := hd (ha j) (ha i) hn
    exact Finset.disjoint_left.mp hdis hj hc
  · intro h
    rwa [h]

private theorem party_obstruction (I : Instance) (hp : I.IsPartyList)
    (W : Finset ℕ) (hw : I.IsCommittee W) (hn : W ∉ I.LQ) :
    ∃ (i : Fin I.n) (c : ℕ), c ∈ I.C \ W ∧ ∃ l, 1 ≤ l ∧ l ≤ I.k ∧
      I.IsLarge l (I.supporters c) ∧ (I.A i ∩ W).card < l ∧
      ∀ j ∈ I.supporters c, I.A j = I.A i := by
  classical
  have h : ¬ ∀ i : Fin I.n, min (I.k * (I.partyVoters i).card / I.n) (I.A i).card ≤
      (W ∩ I.A i).card := fun hx => hn ⟨hw,hx⟩
  push Not at h
  obtain ⟨i, hi⟩ := h
  rw [Finset.inter_comm] at hi
  obtain ⟨hm, hc⟩ := lt_min_iff.mp hi
  obtain ⟨c, ha, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  have hs := party_group I hp i ha
  have hu : (I.A i ∩ W).card < I.k := by
    by_contra! he
    have hcard : (I.partyVoters i).card ≤ I.n := by simpa using Finset.card_le_univ (I.partyVoters i)
    have hx := (Nat.le_div_iff_mul_le I.n_pos).mp (show (I.A i ∩ W).card + 1 ≤
      I.k * (I.partyVoters i).card / I.n from hm)
    have hy := Nat.mul_le_mul_left I.k hcard
    exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le he) I.n_pos).not_ge (hx.trans hy)
  refine ⟨i, c, Finset.mem_sdiff.mpr ⟨I.A_subset i ha, fun h => hn (Finset.mem_inter.mpr ⟨ha,h⟩)⟩,
    (I.A i ∩ W).card + 1, by omega, hu, ?_, by omega, ?_⟩
  · rw [hs]
    exact (Nat.le_div_iff_mul_le I.n_pos).mp hm
  · rw [hs]
    exact fun j hj => (Finset.mem_filter.mp hj).2

private def Paid (I : Instance) (W : Finset ℕ) (q : ℝ) (p : Fin I.n → ℕ → ℝ) : Prop :=
  0 < q ∧
  (∀ i, ∀ c ∈ W, 0 ≤ p i c ∧ p i c ≤ 1) ∧
  (∀ i, ∀ c ∈ W, c ∉ I.A i → p i c = 0) ∧
  (∀ i, ∑ c ∈ W, p i c ≤ q) ∧
  (∀ c ∈ W, ∑ i, p i c = 1) ∧
  (∀ c ∈ I.C \ W, ∑ i ∈ I.supporters c, (q - ∑ d ∈ W, p i d) ≤ 1)

private theorem prices (I : Instance) (W : Finset ℕ) (hw : I.IsCommittee W) :
    W ∈ Priceability I ↔ ∃ q p, Paid I W q p := by
  classical
  have hn : 0 < (I.n : ℝ) := by exact_mod_cast I.n_pos
  constructor
  · rintro ⟨_,B,p,hB,hr,ha,hb,hc,hd,he⟩
    have hz (i) (c) (hc : c ∈ I.C) (hw : c ∉ W) : p i c = 0 := by
      have heq : ∑ j : Fin I.n, (0 : ℝ) = ∑ j, p j c := by
        rw [hd c (Finset.mem_sdiff.mpr ⟨hc,hw⟩)]
        simp
      exact ((Finset.sum_eq_sum_iff_of_le (fun j _ => (hr j c hc).1)).mp heq i (Finset.mem_univ _)).symm
    have hsum (i) : ∑ c ∈ W, p i c = ∑ c ∈ I.C, p i c := Finset.sum_subset hw.1 (hz i)
    refine ⟨B / I.n,p,div_pos hB hn,fun i c h => hr i c (hw.1 h),
      fun i c h => ha i c (hw.1 h),fun i => (hsum i).le.trans (hb i),hc,?_⟩
    intro c h
    have hA (i) : ∑ d ∈ W, p i d = ∑ d ∈ I.A i, p i d :=
      (hsum i).trans (Finset.sum_subset (I.A_subset i) (ha i)).symm
    simpa only [hA] using he c h
  · rintro ⟨q,p,hq,hr,ha,hb,hc,he⟩
    let g := fun (i : Fin I.n) (c : ℕ) => if c ∈ W then p i c else 0
    have hd : q * (I.n : ℝ) / I.n = q := mul_div_cancel_right₀ q hn.ne'
    have hsum (i) : ∑ c ∈ W, p i c = ∑ c ∈ I.C, g i c := by
      simp only [g,Finset.sum_ite_mem,Finset.inter_eq_right.mpr hw.1]
    have hA (i) (c) (_ : c ∈ I.C) (h : c ∉ I.A i) : g i c = 0 := by
      by_cases hm : c ∈ W
      · exact (if_pos hm).trans (ha i c hm h)
      · exact if_neg hm
    refine ⟨hw,q * I.n,g,mul_pos hq hn,?_,hA,?_,?_,?_,?_⟩
    · intro i c _
      by_cases hm : c ∈ W
      · simpa [g,hm] using hr i c hm
      · simp [g,hm]
    · intro i
      rw [hd,← hsum i]
      exact hb i
    · intro c h
      simpa [g,h] using hc c h
    · intro c h
      simp [g,(Finset.mem_sdiff.mp h).2]
    · intro c h
      have hA' (i) : ∑ d ∈ I.A i, g i d = ∑ d ∈ W, p i d :=
        (Finset.sum_subset (I.A_subset i) (hA i)).trans (hsum i).symm
      simpa only [hd,hA'] using he c h

private theorem assignment (I : Instance) (W : Finset ℕ) (hw : I.IsCommittee W)
    (q : ℕ) (hq : 0 < q) (a : ℕ → Fin I.n) (ha : ∀ c ∈ W, c ∈ I.A (a c))
    (hb : ∀ i : Fin I.n, (W.filter fun c => a c = i).card ≤ q)
    (hd : ∀ c ∈ I.C \ W, (I.supporters c).card * q ≤
      (∑ i ∈ I.supporters c, (W.filter fun d => a d = i).card) + 1) : W ∈ Priceability I := by
  classical
  apply (prices I W hw).mpr
  let p := fun (i : Fin I.n) (c : ℕ) => if a c = i then (1 : ℝ) else 0
  have hsum (i : Fin I.n) : ∑ c ∈ W, p i c = ((W.filter fun c => a c = i).card : ℝ) := by
    simp [p,← Finset.sum_filter]
  refine ⟨q,p,by exact_mod_cast hq,?_,?_,?_,?_,?_⟩
  · intro i c _
    simp only [p]
    split <;> norm_num
  · intro i c hc he
    exact if_neg (fun e : a c = i => he (e ▸ ha c hc))
  · intro i
    rw [hsum]
    exact_mod_cast hb i
  · intro c hc
    simp [p]
  · intro c hc
    simp only [hsum,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    rw [sub_le_iff_le_add,add_comm]
    exact_mod_cast hd c hc

private theorem paid_approval (I : Instance) (W : Finset ℕ)
    (h : W ∈ Priceability I) (c) (hc : c ∈ W) : ∃ i, c ∈ I.A i := by
  obtain ⟨q,p,_,_,ha,_,hb,_⟩ := (prices I W h.1).mp h
  by_contra! hn
  have hz (i) := ha i c hc (hn i)
  have hh := hb c hc
  simp [hz] at hh

private theorem monotone_price : Monotonicity Priceability := by
  intro I W hw A' hA hm
  let J := I.withProfile A' hA
  obtain ⟨q,p,hq,hr,ha,hb,hc,hd⟩ := (prices I W hw.1).mp hw
  apply (prices J W hw.1).mpr
  refine ⟨q,p,hq,hr,?_,hb,hc,?_⟩
  · intro i c h hn
    exact ha i c h (fun hx => hn ((hm i).1 hx))
  · intro c h
    have he : J.supporters c = I.supporters c := by
      ext i
      erw [in_support J,in_support I]
      change c ∈ A' i ↔ c ∈ I.A i
      exact ⟨fun hx => Classical.byContradiction fun hn =>
        (Finset.mem_sdiff.mp h).2 ((hm i).2 (Finset.mem_sdiff.mpr ⟨hx,hn⟩)),fun hx => (hm i).1 hx⟩
    rw [he]
    exact hd c h

private theorem transfer (I J : Instance) (W U : Finset ℕ)
    (hem : I.LocallyEmbeds J Finset.univ W Finset.univ U)
    (hu : U ∈ Priceability J) : W ∈ Priceability I := by
  classical
  obtain ⟨_,hW,hU,φ,σ,hj,hi,_,hw,he⟩ := hem
  have hb : Function.Bijective φ := by
    constructor
    · exact fun _ _ h => hj.injOn (Finset.mem_univ _) (Finset.mem_univ _) h
    · intro y
      obtain ⟨x,_,hx⟩ := hj.surjOn (show y ∈ (Finset.univ : Finset (Fin J.n)) from Finset.mem_univ _)
      exact ⟨x,hx⟩
  have hs : W ⊆ I.relevant W Finset.univ := Finset.subset_union_left
  have hσ : Set.InjOn σ (W : Set ℕ) := hi.mono hs
  obtain ⟨q,p,hq,hr,ha,hb',hc,hd⟩ := (prices J U hU).mp hu
  let r := fun (i : Fin I.n) (c : ℕ) => p (φ i) (σ c)
  have hsum (i : Fin I.n) : ∑ d ∈ W, r i d = ∑ d ∈ U, p (φ i) d := by
    rw [← hw, Finset.sum_image hσ]
  have hw' (c) (h : c ∈ W) : σ c ∈ U := hw ▸ Finset.mem_image_of_mem σ h
  apply (prices I W hW).mpr
  refine ⟨q,r,hq,fun i c h => hr (φ i) _ (hw' c h),?_,?_,?_,?_⟩
  · intro i c h hn
    exact ha _ _ (hw' c h) fun hx => hn ((he i (Finset.mem_univ _) c (hs h)).mpr hx)
  · exact fun i => (hsum i).le.trans (hb' (φ i))
  · intro c h
    exact (Fintype.sum_equiv (Equiv.ofBijective φ hb) _ (fun j => p j (σ c)) (fun _ => rfl)).trans
      (hc _ (hw' c h))
  · intro c h
    by_cases hn : (I.supporters c).Nonempty
    · obtain ⟨i,hin⟩ := hn
      have ha' := (in_support I c i).mp hin
      have hx : c ∈ I.relevant W Finset.univ :=
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha'⟩)
      have hsc : σ c ∈ J.C \ U := by
        refine Finset.mem_sdiff.mpr ⟨J.A_subset _ ((he i (Finset.mem_univ _) c hx).mp ha'),?_⟩
        intro hσ'
        rw [← hw] at hσ'
        obtain ⟨b,hb'',heq⟩ := Finset.mem_image.mp hσ'
        exact (Finset.mem_sdiff.mp h).2 ((hi (hs hb'') hx heq : b = c) ▸ hb'')
      apply le_trans _ (hd _ hsc)
      apply le_of_eq
      refine Finset.sum_bijective φ hb ?_ ?_
      · intro j
        rw [in_support,in_support]
        exact he j (Finset.mem_univ _) c hx
      · intro j hj
        rw [hsum j]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

private theorem priceWit : WitnessBased Priceability := by
  classical
  let w : WitnessFn := fun I W => {N | N = Finset.univ ∧ W ∉ Priceability I}
  refine ⟨w,?_,?_,?_⟩
  · intro I W _ hx
    have he : (∅ : Finset (Fin I.n)) = Finset.univ := hx.1
    have hi : (⟨0,I.n_pos⟩ : Fin I.n) ∈ (∅ : Finset (Fin I.n)) := he.symm ▸ Finset.mem_univ _
    exact Finset.notMem_empty _ hi
  · intro I W _
    constructor
    · intro h
      exact Set.eq_empty_of_forall_notMem (fun N hn => hn.2 h)
    · intro he
      by_contra hn
      have hh : Finset.univ ∈ w I W := ⟨rfl,hn⟩
      rw [he] at hh
      exact hh
  · rintro I J W U N T hn ⟨rfl,hbad⟩ hem
    have hT : T = Finset.univ := by
      apply Finset.eq_univ_of_card
      obtain ⟨_,_,_,φ,σ,hj,_⟩ := hem
      have hct : (Finset.univ : Finset (Fin I.n)).card = T.card := by simpa using hj.ncard_eq
      rw [← hct,Finset.card_univ,Fintype.card_fin,Fintype.card_fin,hn]
    subst T
    exact ⟨rfl,fun hu => hbad (transfer I J W U hem hu)⟩

private theorem quota_pr : LowerQuota Priceability := by
  classical
  intro I hp W hw
  obtain ⟨q,p,hq,hr,ha,hb,hc,hd⟩ := (prices I W hw.1).mp hw
  by_contra hn
  obtain ⟨i,c,hc',l,hl,hk,hg,hbad,he⟩ := party_obstruction I hp W hw.1 hn
  let N := I.supporters c
  let X := I.A i ∩ W
  let spend := fun (i : Fin I.n) => ∑ d ∈ W, p i d
  have htotal : ∑ j, spend j = (I.k : ℝ) := by
    unfold spend
    rw [Finset.sum_comm,Finset.sum_congr rfl hc]
    simp [hw.1.2]
  have hsN (j) (hj : j ∈ N) : spend j = ∑ d ∈ X, p j d := by
    symm
    apply Finset.sum_subset Finset.inter_subset_right
    intro d hw' hx
    apply ha j d hw'
    rw [he j hj]
    exact fun h => hx (Finset.mem_inter.mpr ⟨h,hw'⟩)
  have hsmall : ∑ j ∈ N, spend j ≤ (X.card : ℝ) := by
    rw [Finset.sum_congr rfl hsN,Finset.sum_comm]
    calc
      _ ≤ ∑ _ ∈ X, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro d h
        have hh : d ∈ W := (Finset.mem_inter.mp h).2
        rw [← hc d hh]
        exact Finset.sum_le_univ_sum_of_nonneg (fun j => (hr j d hh).1)
      _ = _ := by simp
  have hzero (j) : 0 ≤ q - spend j := sub_nonneg.mpr (hb j)
  have htot : ∑ j, (q - spend j) = (I.n : ℝ) * q - I.k := by
    rw [Finset.sum_sub_distrib,htotal]
    simp
  have hNN : ∑ j ∈ N, (q - spend j) = (N.card : ℝ) * q - ∑ j ∈ N, spend j := by
    rw [Finset.sum_sub_distrib]
    simp
  have hle : (I.k : ℝ) ≤ I.n * q := by
    have h := Finset.sum_nonneg (s := Finset.univ) (fun j _ => hzero j)
    rwa [htot, sub_nonneg] at h
  have hreal : (l : ℝ) * I.n ≤ I.k * (N.card : ℝ) := by
    exact_mod_cast (show l * I.n ≤ I.k * N.card from hg)
  have hnp : 0 < (I.n : ℝ) := by exact_mod_cast I.n_pos
  have hsize : (l : ℝ) ≤ N.card * q := by
    apply le_of_mul_le_mul_right _ hnp
    exact hreal.trans ((mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg N.card)).trans_eq (by ring))
  have hx : (X.card : ℝ) + 1 ≤ l := by exact_mod_cast (show X.card + 1 ≤ l from hbad)
  have hbound : (N.card : ℝ) * q - ∑ j ∈ N, spend j ≤ 1 :=
    hNN.ge.trans (hd c hc')
  have hrest := Finset.sum_le_univ_sum_of_nonneg (s := N) hzero
  rw [htot,hNN] at hrest
  have hg' : (I.k : ℝ) < I.n * q := by linarith
  have hnpos : 0 < (N.card : ℝ) := by
    by_contra! h
    have h' : (l : ℝ) ≤ 0 := hsize.trans (mul_nonpos_of_nonpos_of_nonneg h hq.le)
    exact (by exact_mod_cast (show 0 < l from hl) : (0 : ℝ) < l).not_ge h'
  have hstrict : (l : ℝ) < N.card * q := by
    apply lt_of_mul_lt_mul_right _ hnp.le
    exact lt_of_le_of_lt hreal ((mul_lt_mul_of_pos_right hg' hnpos).trans_eq (by ring))
  linarith

private theorem smallneg : ¬LowerQuotaExtension Priceability ∧
    ¬RobustnessToFullySatisfied Priceability ∧ ¬IndependenceOfApprovalSwaps Priceability := by
  classical
  let I : Instance := ⟨2,by decide,{0,1},fun i => if i.val = 0 then {0} else {1},
    fun _ => by split <;> decide,2,by decide,by decide⟩
  let W : Finset ℕ := {0,1}
  let payer : ℕ → Fin I.n := fun c => if c = 0 then ⟨0,by decide⟩ else ⟨1,by decide⟩
  have hw : W ∈ Priceability I :=
    assignment I W ⟨by decide,by decide⟩ 1 (by decide) payer (by decide) (by decide) (by decide)
  let A' : Fin I.n → Finset ℕ := fun _ => {0}
  let hA : ∀ i, A' i ⊆ I.C := by decide
  let J := I.withProfile A' hA
  have hbad : W ∉ Priceability J := by
    intro h
    obtain ⟨i,hi⟩ := paid_approval J W h 1 (by decide)
    exact (by decide : 1 ∉ ({0} : Finset ℕ)) hi
  refine ⟨?_,?_,fun h => hbad (h I W hw A' hA (by decide))⟩
  · intro h
    have hp : J.IsPartyList := by
      refine ⟨{{0},{1}}, ?_, ?_, by decide, ?_⟩
      · simp
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | contradiction | decide
      · intro j
        change ({0} : Finset ℕ) ∈ ({{0},{1}} : Finset (Finset ℕ))
        simp
    apply hbad
    rw [h J hp]
    exact ⟨hw.1,by decide⟩
  · intro h
    let E := fun _ : Fin I.n => (∅ : Finset ℕ)
    let hs : ∀ i, E i ⊆ I.C := by decide
    have hn := h I W hw E hs (by decide)
    obtain ⟨i,hi⟩ := paid_approval _ _ hn 0 (by decide)
    exact Finset.notMem_empty 0 hi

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

private theorem easy_price (I : Instance) (W : Finset ℕ) (hw : I.IsCommittee W)
    (z : Fin I.n) (h : W ⊆ I.A z) (he : ∀ i, I.A i ⊆ W) : W ∈ Priceability I := by
  apply assignment I W hw W.card (by rw [hw.2];exact I.k_pos) (fun _ => z)
  · exact fun _ ha => h ha
  · exact fun _ => Finset.card_le_card (Finset.filter_subset _ _)
  · intro c hc
    have hz : I.supporters c = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      exact fun i hi => (Finset.mem_sdiff.mp hc).2 (he i ((in_support I c i).mp hi))
    simp [hz]

private theorem witness_negatives : (¬∃ w : WitnessFn, IndividualDiscontentment Priceability w) ∧
    (¬∃ w : WitnessFn, MergeProofness Priceability w) := by
  classical
  let I : Instance := ⟨4,by decide,{0,1,2,3},fun i =>
    if i.val = 0 then {0,1,2} else if i.val = 3 then {3} else {2},
    fun _ => by split_ifs <;> decide,3,by decide,by decide⟩
  let W : Finset ℕ := {0,1,2}
  let z : Fin I.n := ⟨0,by decide⟩
  let u : Fin I.n := ⟨1,by decide⟩
  let v : Fin I.n := ⟨2,by decide⟩
  let t : Fin I.n := ⟨3,by decide⟩
  have hw : I.IsCommittee W := ⟨by decide,by decide⟩
  have hf : W ∉ Priceability I := by
    intro h
    obtain ⟨q,p,_,hr,ha,hb,hc,hd⟩ := (prices I W hw).mp h
    have only (c : ℕ) (he : c ∈ ({0,1} : Finset ℕ)) : p z c = 1 := by
      have hcw : c ∈ W := (by decide : ({0,1} : Finset ℕ) ⊆ W) he
      have hm := hc c hcw
      rw [Finset.sum_eq_single z] at hm
      · exact hm
      · intro j _ hj
        exact ha j c hcw ((by decide : ∀ j : Fin I.n, j ≠ z → ∀ c ∈ ({0,1} : Finset ℕ), c ∉ I.A j) j hj c he)
      · simp
    have h0 := only 0 (by decide)
    have h1 := only 1 (by decide)
    have h2 := (hr z 2 (by decide)).1
    have hg := hb z
    simp [W,Finset.sum_insert] at hg
    have hq := hd 3 (by decide)
    rw [show I.supporters 3 = {t} by decide,Finset.sum_singleton] at hq
    have ht : ∑ c ∈ W, p t c = 0 :=
      Finset.sum_eq_zero (fun c h => ha t c h ((by decide : ∀ c ∈ W, c ∉ I.A t) c h))
    rw [ht] at hq
    linarith
  have necessary (w : WitnessFn) (h : IsWitnessFunction Priceability w)
      (N : Finset (Fin I.n)) (hn : N ∈ w I W) : u ∈ N ∧ t ∈ N := by
    constructor
    · by_contra hne
      let A' := fun i : Fin I.n => if i = u then W else I.A i
      let hA : ∀ i, A' i ⊆ I.C := by decide
      apply unchanged_witness h I W hw N hn A' hA
        (fun i hi => if_neg (fun he : i = u => hne (he ▸ hi)))
      let a := fun c : ℕ => if c = 0 then z else if c = 1 then u else v
      exact assignment _ _ hw 1 (by decide) a (by decide) (by decide) (by decide)
    · by_contra hne
      let A' := fun i : Fin I.n => if i = t then ∅ else I.A i
      let hA : ∀ i, A' i ⊆ I.C := by decide
      apply unchanged_witness h I W hw N hn A' hA
        (fun i hi => if_neg (fun he : i = t => hne (he ▸ hi)))
      exact easy_price _ _ hw z (by decide) (by decide)
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨N,hN⟩ := Set.nonempty_iff_ne_empty.mpr (mt (h.1.2.1 I W hw).mpr hf)
    obtain ⟨hu,ht⟩ := necessary w h.1 N hN
    let j := if z ∈ N then z else u
    have hj : j ∈ N := by unfold j; split <;> assumption
    let J := I.copyBallot N j
    have hJ : W ∈ Priceability J := by
      apply easy_price J W hw z
      · change W ⊆ (if z ∈ N then I.A j else I.A z)
        by_cases hz : z ∈ N
        · rw [if_pos hz,show j = z from if_pos hz]
          decide
        · rw [if_neg hz]
          decide
      · change ∀ i : Fin I.n, (if i ∈ N then I.A j else I.A i) ⊆ W
        intro i
        split
        · unfold j
          split <;> decide
        · rename_i hi
          exact (by decide : ∀ i : Fin I.n, i ≠ t → I.A i ⊆ W) i (fun e => hi (e.symm ▸ ht))
    have hh : N ∈ w J W := h.2 I W hw N hN j hj
    rw [(h.1.2.1 J W hw).mp hJ] at hh
    exact hh
  · rintro ⟨w,h⟩
    obtain ⟨N,hN⟩ := Set.nonempty_iff_ne_empty.mpr (mt (h.1.2.1 I W hw).mpr hf)
    obtain ⟨hu,ht⟩ := necessary w h.1 N hN
    let A' := fun i : Fin I.n => if i = t then ({2,3} : Finset ℕ) else I.A i
    let hA : ∀ i, A' i ⊆ I.C := by decide
    let J := I.withProfile A' hA
    let a := fun c : ℕ => if c = 2 then t else z
    have hJ : W ∈ Priceability J :=
      assignment J W hw 2 (by decide) a (by decide) (by decide) (by decide)
    have hh : N ∈ w J W := by
      apply h.2 I W hw N hN A' hA
      · exact fun i hi => if_neg (fun e : i = t => hi (e.symm ▸ ht))
      · intro i hi
        refine ⟨(by decide : ∀ i : Fin I.n, I.A i ⊆ A' i) i,?_⟩
        by_cases he : i = t
        · subst i
          have hs : A' t ⊆ I.A t ∪ I.A u := by decide
          exact hs.trans (Finset.union_subset (Finset.subset_biUnion_of_mem I.A ht)
            (Finset.subset_biUnion_of_mem I.A hu))
        · change (if i = t then ({2,3} : Finset ℕ) else I.A i) ⊆ N.biUnion I.A
          rw [if_neg he]
          exact Finset.subset_biUnion_of_mem I.A hi
    rw [(h.1.2.1 J W hw).mp hJ] at hh
    exact hh

theorem solution :
    WitnessBased Priceability ∧ IndependenceOfLosers Priceability ∧ Monotonicity Priceability ∧
      LowerQuota Priceability ∧ ¬LowerQuotaExtension Priceability ∧
      ¬RobustnessToFullySatisfied Priceability ∧ ¬IndependenceOfApprovalSwaps Priceability ∧
      (¬∃ w : WitnessFn, IndividualDiscontentment Priceability w) ∧
      (¬∃ w : WitnessFn, MergeProofness Priceability w) ∧
      (¬∃ w : WitnessFn, CohesivenessBased Priceability w) := by
  obtain ⟨w,hw⟩ := priceWit
  obtain ⟨hl,hr,hs⟩ := smallneg
  refine ⟨⟨w,hw⟩,(lemma_9_witness_based_axioms Priceability w hw).1,monotone_price,
    quota_pr,hl,hr,hs,witness_negatives.1,witness_negatives.2,?_⟩
  rintro ⟨v,hv⟩
  exact hr ((lemma_9_witness_based_axioms Priceability v hv.1).2 hv)
