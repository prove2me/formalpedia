-- Prove2me | solution 1 for IdentifyControl.KR.theorem_2_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:15:30.103481+00:00
-- url     : https://prove2.me/submissions/f90ce60b-1b6b-4350-9418-776909efacf2

import Theorems.hex_c3.hex_b7.Thm_IdentifyControl_KR_theorem_2_3_deriv
import Theorems.hex_5d.hex_35.Thm_IdentifyControl_KR_theorem_2_5_unif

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

-- ===== Solutions/IC26.lean =====
section

set_option autoImplicit false

/-! # Khot–Regev Theorem 2.6 from Russo–Margulis and Friedgut's theorem -/

namespace IC41

open IdentifyControl.KR Finset

lemma muP_cont {N : ℕ} (𝓕 : Finset (Finset (Fin N))) : Continuous fun q : ℝ => muP q 𝓕 := by
  unfold muP
  fun_prop

theorem theorem_2_6_main (p ε η : ℝ) (hp : 0 < p) (hε : 0 < ε) (hpε : p + ε < 1) (hη : 0 < η) :
    ∃ T : ℕ, ∀ (N : ℕ) (𝓕 : Finset (Finset (Fin N))), (∀ F ∈ 𝓕, ∀ G, F ⊆ G → G ∈ 𝓕) →
      ∃ (p' : ℝ) (C : Finset (Fin N)) (𝓕c : Finset (Finset (Fin N))),
        p < p' ∧ p' < p + ε ∧ C.card ≤ T ∧
        (∀ F G : Finset (Fin N), F ∩ C = G ∩ C → (F ∈ 𝓕c ↔ G ∈ 𝓕c)) ∧
        ∑ i, inflP p' 𝓕 i ≤ 1 / ε ∧
        muP p' (symmDiff 𝓕 𝓕c) < η := by
  obtain ⟨T, hT⟩ := theorem_2_5_unif p (p + ε) (1 / ε) (η / 2) hp (by linarith) hpε (by positivity)
  refine ⟨T, fun N 𝓕 hm => ?_⟩
  -- mean value theorem for `q ↦ μ_q(𝓕)` on `[p, p + ε]`
  obtain ⟨p', hp', hslope⟩ := exists_hasDerivAt_eq_slope (fun q => muP q 𝓕)
    (fun q => ∑ i, inflP q 𝓕 i) (by linarith : p < p + ε) (muP_cont 𝓕).continuousOn
    (fun x hx => theorem_2_3_deriv 𝓕 hm (by linarith [hx.1]) (by linarith [hx.2]))
  obtain ⟨hp'1, hp'2⟩ := hp'
  have hb1 : muP (p + ε) 𝓕 ≤ 1 := by
    rw [← muS_univ]; exact muS_le_one (by linarith) hpε.le _ _
  have hb0 : 0 ≤ muP p 𝓕 := by
    rw [← muS_univ]; exact muS_nonneg hp.le (by linarith) _ _
  have has : ∑ i, inflP p' 𝓕 i ≤ 1 / ε := by
    rw [hslope, show p + ε - p = ε by ring]
    apply div_le_div_of_nonneg_right _ hε.le
    linarith
  obtain ⟨C, 𝓕c, hC, hcore, hsd⟩ := hT p' hp'1.le hp'2.le N 𝓕 has
  exact ⟨p', C, 𝓕c, hp'1, hp'2, hC, hcore, has, by linarith⟩

end IC41

end

open IdentifyControl.KR

theorem solution (p ε η : ℝ) (hp : 0 < p) (hε : 0 < ε) (hpε : p + ε < 1) (hη : 0 < η) :
    ∃ T : ℕ, ∀ (N : ℕ) (𝓕 : Finset (Finset (Fin N))), (∀ F ∈ 𝓕, ∀ G, F ⊆ G → G ∈ 𝓕) →
      ∃ (p' : ℝ) (C : Finset (Fin N)) (𝓕c : Finset (Finset (Fin N))),
        p < p' ∧ p' < p + ε ∧ C.card ≤ T ∧
        (∀ F G : Finset (Fin N), F ∩ C = G ∩ C → (F ∈ 𝓕c ↔ G ∈ 𝓕c)) ∧
        ∑ i, inflP p' 𝓕 i ≤ 1 / ε ∧
        muP p' (symmDiff 𝓕 𝓕c) < η :=
  IC41.theorem_2_6_main p ε η hp hε hpε hη
