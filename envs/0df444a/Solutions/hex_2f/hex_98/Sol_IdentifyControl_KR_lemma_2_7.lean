-- Prove2me | solution 1 for IdentifyControl.KR.lemma_2_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:04:18.323586+00:00
-- url     : https://prove2.me/submissions/a04be3c5-49bf-4baa-b7bb-b4a97133033f

import Definitions.hex_1b.hex_04.Def_IdentifyControl_KRBiased

set_option autoImplicit false

-- ===== Solutions/IC41A.lean =====
section

set_option autoImplicit false

/-! # Biased measures on finite universes: product formula and elementary bounds -/

namespace IC41

open IdentifyControl.KR Finset

section general
variable {α : Type} [DecidableEq α]

/-- weight of a set `H ⊆ S` -/
noncomputable def w (p : ℝ) (S H : Finset α) : ℝ := p ^ H.card * (1 - p) ^ (S.card - H.card)

lemma muS_eq (p : ℝ) (S : Finset α) (𝓗 : Finset (Finset α)) :
    muS p S 𝓗 = ∑ H ∈ S.powerset.filter (· ∈ 𝓗), w p S H := by
  unfold muS w
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext H; simp [and_comm]

lemma muS_eq_ite (p : ℝ) (S : Finset α) (𝓗 : Finset (Finset α)) :
    muS p S 𝓗 = ∑ H ∈ S.powerset, if H ∈ 𝓗 then w p S H else 0 := by
  rw [muS_eq, Finset.sum_filter]

lemma muS_pfilter (p : ℝ) (S : Finset α) (P : Finset α → Prop) [DecidablePred P] :
    muS p S (S.powerset.filter P) = ∑ H ∈ S.powerset, if P H then w p S H else 0 := by
  rw [muS_eq_ite]
  apply Finset.sum_congr rfl
  intro H hH
  simp only [Finset.mem_filter, hH, true_and]

lemma w_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S H : Finset α) : 0 ≤ w p S H := by
  unfold w
  exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

lemma sum_w (p : ℝ) (S : Finset α) : ∑ H ∈ S.powerset, w p S H = 1 := by
  unfold w
  rw [Finset.sum_pow_mul_eq_add_pow]
  simp

lemma muS_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset α) (𝓗 : Finset (Finset α)) :
    0 ≤ muS p S 𝓗 := by
  rw [muS_eq]
  exact Finset.sum_nonneg (fun H _ => w_nonneg hp0 hp1 S H)

lemma muS_le_muS {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset α) {𝓗 𝓗' : Finset (Finset α)}
    (h : ∀ H, H ⊆ S → H ∈ 𝓗 → H ∈ 𝓗') : muS p S 𝓗 ≤ muS p S 𝓗' := by
  rw [muS_eq_ite, muS_eq_ite]
  apply Finset.sum_le_sum
  intro H hH
  rw [Finset.mem_powerset] at hH
  by_cases h1 : H ∈ 𝓗
  · rw [if_pos h1, if_pos (h H hH h1)]
  · rw [if_neg h1]
    split_ifs
    · exact w_nonneg hp0 hp1 S H
    · exact le_rfl

lemma muS_congr (p : ℝ) (S : Finset α) {𝓗 𝓗' : Finset (Finset α)}
    (h : ∀ H, H ⊆ S → (H ∈ 𝓗 ↔ H ∈ 𝓗')) : muS p S 𝓗 = muS p S 𝓗' := by
  rw [muS_eq_ite, muS_eq_ite]
  apply Finset.sum_congr rfl
  intro H hH
  rw [Finset.mem_powerset] at hH
  by_cases h1 : H ∈ 𝓗
  · rw [if_pos h1, if_pos ((h H hH).1 h1)]
  · rw [if_neg h1, if_neg (fun h2 => h1 ((h H hH).2 h2))]

lemma muS_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset α) (𝓗 : Finset (Finset α)) :
    muS p S 𝓗 ≤ 1 := by
  rw [muS_eq_ite, ← sum_w p S]
  apply Finset.sum_le_sum
  intro H _
  split_ifs
  · exact le_rfl
  · exact w_nonneg hp0 hp1 S H

/-- the measure of the complement -/
lemma muS_compl (p : ℝ) (S : Finset α) (𝓗 : Finset (Finset α)) :
    muS p S (S.powerset.filter (· ∉ 𝓗)) = 1 - muS p S 𝓗 := by
  rw [muS_pfilter, muS_eq_ite, ← sum_w p S, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro H _
  by_cases h : H ∈ 𝓗 <;> simp [h]

lemma muS_union_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset α) (𝓗₁ 𝓗₂ : Finset (Finset α)) :
    muS p S (𝓗₁ ∪ 𝓗₂) ≤ muS p S 𝓗₁ + muS p S 𝓗₂ := by
  rw [muS_eq_ite, muS_eq_ite, muS_eq_ite, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro H _
  have := w_nonneg hp0 hp1 S H
  by_cases h1 : H ∈ 𝓗₁ <;> by_cases h2 : H ∈ 𝓗₂ <;> simp [h1, h2] <;> linarith

lemma muS_inter_ge {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset α) (𝓗₁ 𝓗₂ : Finset (Finset α)) :
    muS p S 𝓗₁ + muS p S 𝓗₂ - 1 ≤ muS p S (𝓗₁ ∩ 𝓗₂) := by
  rw [muS_eq_ite, muS_eq_ite, muS_eq_ite, ← sum_w p S, sub_le_iff_le_add, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro H _
  have := w_nonneg hp0 hp1 S H
  by_cases h1 : H ∈ 𝓗₁ <;> by_cases h2 : H ∈ 𝓗₂ <;> simp [h1, h2] <;> linarith

lemma muS_sdiff {p : ℝ} (S : Finset α) {𝓗 𝓗' : Finset (Finset α)} (h : 𝓗' ⊆ 𝓗) :
    muS p S (𝓗 \ 𝓗') = muS p S 𝓗 - muS p S 𝓗' := by
  rw [eq_sub_iff_add_eq, muS_eq_ite, muS_eq_ite, muS_eq_ite, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro H _
  by_cases h1 : H ∈ 𝓗'
  · simp [h1, h h1]
  · simp [h1]

/-- **product formula** for a universe split into two disjoint parts -/
lemma muS_prod (p : ℝ) (A B : Finset α) (hAB : Disjoint A B) (𝓖 : Finset (Finset α)) :
    muS p (A ∪ B) 𝓖 =
      ∑ U ∈ A.powerset, w p A U * muS p B (B.powerset.filter fun D => U ∪ D ∈ 𝓖) := by
  have hR : ∀ U ∈ A.powerset, w p A U * muS p B (B.powerset.filter fun D => U ∪ D ∈ 𝓖) =
      ∑ D ∈ B.powerset, if U ∪ D ∈ 𝓖 then w p A U * w p B D else 0 := by
    intro U _
    rw [muS_pfilter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro D _
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hR, ← Finset.sum_product', muS_eq_ite]
  apply Finset.sum_nbij' (fun H => (H ∩ A, H ∩ B)) (fun x => x.1 ∪ x.2)
  · intro H hH
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset]
    exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset] at hx ⊢
    exact Finset.union_subset_union hx.1 hx.2
  · intro H hH
    simp only [Finset.mem_coe, Finset.mem_powerset] at hH
    rw [← Finset.inter_union_distrib_left]
    exact Finset.inter_eq_left.2 hH
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset] at hx
    have h1 : (x.1 ∪ x.2) ∩ A = x.1 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hx.1]
      have : x.2 ∩ A = ∅ := by
        rw [← Finset.disjoint_iff_inter_eq_empty]
        exact (hAB.mono_right hx.2).symm
      rw [this, Finset.union_empty]
    have h2 : (x.1 ∪ x.2) ∩ B = x.2 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hx.2]
      have : x.1 ∩ B = ∅ := by
        rw [← Finset.disjoint_iff_inter_eq_empty]
        exact hAB.mono_left hx.1
      rw [this, Finset.empty_union]
    rw [h1, h2]
  · intro H hH
    simp only [Finset.mem_coe, Finset.mem_powerset] at hH
    have hU : H ∩ A ∪ H ∩ B = H := by
      rw [← Finset.inter_union_distrib_left]; exact Finset.inter_eq_left.2 hH
    simp only [hU]
    split_ifs
    · unfold w
      have hc : H.card = (H ∩ A).card + (H ∩ B).card := by
        rw [← Finset.card_union_of_disjoint, hU]
        exact hAB.mono Finset.inter_subset_right Finset.inter_subset_right
      have hcA : (H ∩ A).card ≤ A.card := Finset.card_le_card Finset.inter_subset_right
      have hcB : (H ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
      rw [Finset.card_union_of_disjoint hAB, hc]
      rw [show A.card + B.card - ((H ∩ A).card + (H ∩ B).card) =
        (A.card - (H ∩ A).card) + (B.card - (H ∩ B).card) by omega, pow_add, pow_add]
      ring
    · rfl

/-- membership depending only on the part inside `B₁` -/
lemma muS_indep (p : ℝ) (B₁ B₂ : Finset α) (hB : Disjoint B₁ B₂) (𝓚 : Finset (Finset α))
    (h : ∀ D, D ⊆ B₁ ∪ B₂ → (D ∈ 𝓚 ↔ D ∩ B₁ ∈ 𝓚)) :
    muS p (B₁ ∪ B₂) 𝓚 = muS p B₁ 𝓚 := by
  rw [muS_prod p B₁ B₂ hB, muS_eq_ite]
  apply Finset.sum_congr rfl
  intro H hH
  rw [Finset.mem_powerset] at hH
  have : ∀ E, E ⊆ B₂ → (H ∪ E ∈ 𝓚 ↔ H ∈ 𝓚) := by
    intro E hE
    have hsub : H ∪ E ⊆ B₁ ∪ B₂ := Finset.union_subset_union hH hE
    rw [h _ hsub]
    have : (H ∪ E) ∩ B₁ = H := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hH]
      have : E ∩ B₁ = ∅ := by
        rw [← Finset.disjoint_iff_inter_eq_empty]
        exact (hB.mono_right hE).symm
      rw [this, Finset.union_empty]
    rw [this]
  by_cases hK : H ∈ 𝓚
  · rw [if_pos hK]
    have : B₂.powerset.filter (fun E => H ∪ E ∈ 𝓚) = B₂.powerset := by
      apply Finset.filter_true_of_mem
      intro E hE
      exact (this E (Finset.mem_powerset.1 hE)).2 hK
    rw [this]
    have h1 : muS p B₂ B₂.powerset = 1 := by
      rw [muS_eq_ite, ← sum_w p B₂]
      apply Finset.sum_congr rfl
      intro E hE; rw [if_pos hE]
    rw [h1, mul_one]
  · rw [if_neg hK]
    have : B₂.powerset.filter (fun E => H ∪ E ∈ 𝓚) = ∅ := by
      apply Finset.filter_false_of_mem
      intro E hE
      exact fun h' => hK ((this E (Finset.mem_powerset.1 hE)).1 h')
    rw [this]
    simp [muS]

end general

section finN
variable {N : ℕ}

lemma muS_univ (p : ℝ) (𝓕 : Finset (Finset (Fin N))) : muS p Finset.univ 𝓕 = muP p 𝓕 := by
  unfold muS muP
  rw [Finset.card_univ, Fintype.card_fin]
  congr 1
  apply Finset.filter_true_of_mem
  intro F _; exact Finset.subset_univ F

end finN

end IC41

end

-- ===== Solutions/IC41N.lean =====
section

set_option autoImplicit false

/-! # Khot–Regev Lemma 2.7 -/

namespace IC41

open IdentifyControl.KR Finset

variable {N : ℕ}

lemma w_split (p : ℝ) (R0 T D E : Finset (Fin N)) (hR : R0 = univ \ T) (hD : D ⊆ R0) (hE : E ⊆ T) :
    w p univ (D ∪ E) = w p R0 D * w p T E := by
  have hdisj : Disjoint D E := by
    rw [Finset.disjoint_left]; intro x hx hxE
    have := hD hx; rw [hR, Finset.mem_sdiff] at this; exact this.2 (hE hxE)
  have hc : (D ∪ E).card = D.card + E.card := Finset.card_union_of_disjoint hdisj
  have hu : (univ : Finset (Fin N)).card = R0.card + T.card := by
    rw [hR, Finset.card_univ_diff, Finset.card_univ]
    have := Finset.card_le_univ T
    omega
  have h1 : D.card ≤ R0.card := Finset.card_le_card hD
  have h2 : E.card ≤ T.card := Finset.card_le_card hE
  unfold w
  rw [hc, hu, show R0.card + T.card - (D.card + E.card) = (R0.card - D.card) + (T.card - E.card) by omega,
    pow_add, pow_add]
  ring

lemma w_ge_min {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (T E : Finset (Fin N)) (hE : E ⊆ T) :
    (min p (1 - p)) ^ T.card ≤ w p T E := by
  have hm0 : 0 ≤ min p (1 - p) := le_min hp0.le (by linarith)
  have h2 : E.card ≤ T.card := Finset.card_le_card hE
  unfold w
  rw [show T.card = E.card + (T.card - E.card) by omega, pow_add, Nat.add_sub_cancel_left]
  exact mul_le_mul (pow_le_pow_left₀ hm0 (min_le_left _ _) _)
    (pow_le_pow_left₀ hm0 (min_le_right _ _) _) (pow_nonneg hm0 _) (pow_nonneg hp0.le _)

theorem lemma_2_7_main (𝓕 : Finset (Finset (Fin N))) (hmono : ∀ F ∈ 𝓕, ∀ G, F ⊆ G → G ∈ 𝓕)
    (η p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (T : Finset (Fin N)) (hT : ∀ i ∈ T, inflP p 𝓕 i < η) :
    muP p 𝓕 - η * T.card / (min p (1 - p)) ^ T.card ≤ muP p (𝓕.filter fun F => F \ T ∈ 𝓕) := by
  classical
  have hpa : 0 ≤ p := hp0.le
  have hpb : p ≤ 1 := hp1.le
  set m := min p (1 - p) with hm
  have hmpos : 0 < m := lt_min hp0 (by linarith)
  set 𝓕' := 𝓕.filter fun F => F \ T ∈ 𝓕 with h𝓕'
  have hsub : 𝓕' ⊆ 𝓕 := Finset.filter_subset _ _
  rcases Finset.eq_empty_or_nonempty T with hT0 | ⟨τ0, hτ0⟩
  · subst hT0
    have : 𝓕' = 𝓕 := by
      rw [h𝓕']; apply Finset.filter_true_of_mem; intro F hF; simpa using hF
    rw [this]; simp
  haveI : Nonempty (Fin N) := ⟨τ0⟩
  rw [← muS_univ, ← muS_univ]
  have hdiff : muS p univ 𝓕 - muS p univ 𝓕' = muS p univ (𝓕 \ 𝓕') := (muS_sdiff univ hsub).symm
  set R0 : Finset (Fin N) := univ \ T with hR0
  have hdisj : Disjoint R0 T := Finset.sdiff_disjoint
  have huniv : (univ : Finset (Fin N)) = R0 ∪ T := by
    rw [hR0, Finset.sdiff_union_of_subset (Finset.subset_univ _)]
  -- the sets `D ⊆ R0` outside `𝓕` with `D ∪ T ∈ 𝓕`
  set P := R0.powerset.filter fun D => D ∉ 𝓕 ∧ D ∪ T ∈ 𝓕 with hP
  have hbound1 : muS p univ (𝓕 \ 𝓕') ≤ ∑ D ∈ P, w p R0 D := by
    rw [huniv, muS_prod p R0 T hdisj, hP, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro D hD
    rw [Finset.mem_powerset] at hD
    have hw := w_nonneg hpa hpb R0 D
    split_ifs with h
    · have := muS_le_one hpa hpb T (T.powerset.filter fun E => D ∪ E ∈ 𝓕 \ 𝓕')
      nlinarith
    · have : T.powerset.filter (fun E => D ∪ E ∈ 𝓕 \ 𝓕') = ∅ := by
        apply Finset.filter_false_of_mem
        intro E hE
        rw [Finset.mem_powerset] at hE
        rw [Finset.mem_sdiff, h𝓕', Finset.mem_filter]
        have hDE : (D ∪ E) \ T = D := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hx | hx, hxT⟩
            · exact hx
            · exact absurd (hE hx) hxT
          · intro hx
            refine ⟨Or.inl hx, fun hxT => ?_⟩
            have := hD hx; rw [hR0, Finset.mem_sdiff] at this; exact this.2 hxT
        rw [hDE]
        push Not at h
        intro ⟨h1, h2⟩
        by_cases hDF : D ∈ 𝓕
        · exact h2 ⟨h1, hDF⟩
        · exact absurd (hmono _ h1 _ (Finset.union_subset_union le_rfl hE)) (h hDF)
      rw [this]; simp [muS]
  -- pivotal sets
  have hex : ∀ D ∈ P, ∃ (E : Finset (Fin N)) (τ : Fin N), E ⊆ T ∧ τ ∈ T ∧ τ ∉ E ∧
      D ∪ E ∉ 𝓕 ∧ D ∪ insert τ E ∈ 𝓕 := by
    intro D hD
    simp only [hP, Finset.mem_filter, Finset.mem_powerset] at hD
    set s := T.powerset.filter fun E => D ∪ E ∉ 𝓕 with hs
    have hsne : s.Nonempty := ⟨∅, by simp [hs, hD.2.1]⟩
    obtain ⟨E, hEs, hEmax⟩ := Finset.exists_max_image s Finset.card hsne
    simp only [hs, Finset.mem_filter, Finset.mem_powerset] at hEs
    have hET : E ≠ T := by rintro rfl; exact hEs.2 hD.2.2
    obtain ⟨τ, hτT, hτE⟩ : ∃ τ ∈ T, τ ∉ E := by
      by_contra h
      push Not at h
      exact hET (Finset.Subset.antisymm hEs.1 h)
    refine ⟨E, τ, hEs.1, hτT, hτE, hEs.2, ?_⟩
    by_contra hin
    have hmem : insert τ E ∈ s := by
      simp only [hs, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.insert_subset hτT hEs.1, hin⟩
    have := hEmax _ hmem
    rw [Finset.card_insert_of_notMem hτE] at this
    omega
  choose! Ef τf hEf using hex
  have hpiv : ∀ D ∈ P, D ∪ Ef D ∈ univ.filter (fun F => xor (decide (insert (τf D) F ∈ 𝓕))
      (decide (F.erase (τf D) ∈ 𝓕)) = true) := by
    intro D hD
    obtain ⟨hE, hτ, hτE, h1, h2⟩ := hEf D hD
    have hτD : τf D ∉ D := by
      intro h
      simp only [hP, Finset.mem_filter, Finset.mem_powerset] at hD
      have := hD.1 h; rw [hR0, Finset.mem_sdiff] at this; exact this.2 hτ
    have hnot : τf D ∉ D ∪ Ef D := by
      rw [Finset.mem_union, not_or]; exact ⟨hτD, hτE⟩
    have hins : insert (τf D) (D ∪ Ef D) = D ∪ insert (τf D) (Ef D) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.erase_eq_of_notMem hnot]
    have h2' : insert (τf D) (D ∪ Ef D) ∈ 𝓕 := hins ▸ h2
    simp [h1, h2']
  have hinj : ∀ D₁ ∈ P, ∀ D₂ ∈ P, D₁ ∪ Ef D₁ = D₂ ∪ Ef D₂ → D₁ = D₂ := by
    have hrec : ∀ D ∈ P, (D ∪ Ef D) \ T = D := by
      intro D hD
      obtain ⟨hE, -⟩ := hEf D hD
      simp only [hP, Finset.mem_filter, Finset.mem_powerset] at hD
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxT⟩
        · exact hx
        · exact absurd (hE hx) hxT
      · intro hx
        refine ⟨Or.inl hx, fun hxT => ?_⟩
        have := hD.1 hx; rw [hR0, Finset.mem_sdiff] at this; exact this.2 hxT
    intro D₁ h₁ D₂ h₂ h
    rw [← hrec D₁ h₁, ← hrec D₂ h₂, h]
  have hbound2 : m ^ T.card * ∑ D ∈ P, w p R0 D ≤ ∑ τ ∈ T, inflP p 𝓕 τ := by
    calc m ^ T.card * ∑ D ∈ P, w p R0 D = ∑ D ∈ P, w p R0 D * m ^ T.card := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro D _; ring
      _ ≤ ∑ D ∈ P, w p univ (D ∪ Ef D) := by
          apply Finset.sum_le_sum
          intro D hD
          obtain ⟨hE, -⟩ := hEf D hD
          have hDR : D ⊆ R0 := by
            simp only [hP, Finset.mem_filter, Finset.mem_powerset] at hD; exact hD.1
          rw [w_split p R0 T D (Ef D) hR0 hDR hE]
          exact mul_le_mul_of_nonneg_left (w_ge_min hp0 hp1 T (Ef D) hE) (w_nonneg hpa hpb R0 D)
      _ = ∑ τ ∈ T, ∑ D ∈ P.filter (fun D => τf D = τ), w p univ (D ∪ Ef D) := by
          rw [Finset.sum_fiberwise_of_maps_to]
          intro D hD; exact (hEf D hD).2.1
      _ ≤ ∑ τ ∈ T, inflP p 𝓕 τ := by
          apply Finset.sum_le_sum
          intro τ _
          unfold inflP
          rw [← muS_univ]
          have himg : ∑ D ∈ P.filter (fun D => τf D = τ), w p univ (D ∪ Ef D) =
              muS p univ ((P.filter fun D => τf D = τ).image fun D => D ∪ Ef D) := by
            rw [muS_eq_ite, Finset.sum_ite, Finset.sum_const_zero, add_zero]
            have e : (univ : Finset (Fin N)).powerset.filter (fun H =>
                H ∈ (P.filter fun D => τf D = τ).image fun D => D ∪ Ef D) =
                (P.filter fun D => τf D = τ).image fun D => D ∪ Ef D := by
              ext H; simp
            rw [e, Finset.sum_image]
            intro D₁ h₁ D₂ h₂ h
            exact hinj D₁ (Finset.mem_filter.1 h₁).1 D₂ (Finset.mem_filter.1 h₂).1 h
          rw [himg]
          apply muS_le_muS hpa hpb
          intro H _ hH
          rw [Finset.mem_image] at hH
          obtain ⟨D, hD, rfl⟩ := hH
          rw [Finset.mem_filter] at hD
          have := hpiv D hD.1
          rw [hD.2] at this
          exact this
  have hsumT : ∑ τ ∈ T, inflP p 𝓕 τ ≤ η * T.card := by
    calc ∑ τ ∈ T, inflP p 𝓕 τ ≤ ∑ τ ∈ T, η := Finset.sum_le_sum (fun τ hτ => (hT τ hτ).le)
      _ = η * T.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hmT : 0 < m ^ T.card := pow_pos hmpos _
  have hfin : muS p univ (𝓕 \ 𝓕') ≤ η * T.card / m ^ T.card := by
    rw [le_div_iff₀ hmT]
    nlinarith [hbound1, hbound2, hsumT]
  linarith

end IC41

end

open IdentifyControl.KR

theorem solution {N : ℕ} (𝓕 : Finset (Finset (Fin N))) (hmono : ∀ F ∈ 𝓕, ∀ G, F ⊆ G → G ∈ 𝓕)
    (η p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (T : Finset (Fin N)) (hT : ∀ i ∈ T, inflP p 𝓕 i < η) :
    muP p 𝓕 - η * T.card / (min p (1 - p)) ^ T.card ≤ muP p (𝓕.filter fun F => F \ T ∈ 𝓕) :=
  IC41.lemma_2_7_main 𝓕 hmono η p hp0 hp1 T hT
