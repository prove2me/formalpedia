-- Prove2me | solution 1 for SFMQueryLower.EmptyMin.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:04:22.049623+00:00
-- url     : https://prove2.me/submissions/6ef4d2f2-5e51-486a-a7e3-795ad001eaef

import Definitions.hex_d6.hex_05.Def_SFMQueryLower_EmptyMin_Nesting
set_option autoImplicit false
namespace SFMQueryLower.EmptyMin
namespace SQ

noncomputable def A_nestCore {n : ℕ} (V P R : Finset (Fin n)) (w : ℕ) (g : Finset (Fin n) → ℝ)
    (A : Finset (Fin n)) : ℝ :=
  if ¬ Disjoint A R then (w : ℝ) * V.card * (V \ A).card
  else if ¬ P ⊆ A then (w : ℝ) * A.card
  else g (A \ P)

lemma A_card_sdiff_union {n : ℕ} {V A B : Finset (Fin n)} (hA : A ⊆ V) (hB : B ⊆ V) :
    ((V \ A).card : ℝ) = (V \ (A ∪ B)).card + (B \ A).card := by
  have h1 : V \ A = (V \ (A ∪ B)) ∪ (B \ A) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hv, ha⟩; by_cases hb : x ∈ B
      · right; exact ⟨hb, ha⟩
      · left; exact ⟨hv, by tauto⟩
    · rintro (⟨hv, h⟩ | ⟨hb, ha⟩)
      · exact ⟨hv, by tauto⟩
      · exact ⟨hB hb, ha⟩
  have h2 : Disjoint (V \ (A ∪ B)) (B \ A) := by
    rw [Finset.disjoint_left]; intro x hx hx'
    simp only [Finset.mem_sdiff, Finset.mem_union] at hx hx'; tauto
  rw [h1, Finset.card_union_of_disjoint h2]; push_cast; ring

lemma A_card_sdiff_inter {n : ℕ} {V A B : Finset (Fin n)} (hA : A ⊆ V) (hB : B ⊆ V) :
    ((V \ (A ∩ B)).card : ℝ) = (V \ B).card + (B \ A).card := by
  have h1 : V \ (A ∩ B) = (V \ B) ∪ (B \ A) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro ⟨hv, h⟩; by_cases hb : x ∈ B
      · right; exact ⟨hb, fun ha => h ⟨ha, hb⟩⟩
      · left; exact ⟨hv, hb⟩
    · rintro (⟨hv, h⟩ | ⟨hb, ha⟩)
      · exact ⟨hv, fun h' => h h'.2⟩
      · exact ⟨hB hb, fun h' => ha h'.1⟩
  have h2 : Disjoint (V \ B) (B \ A) := by
    rw [Finset.disjoint_left]; intro x hx hx'
    simp only [Finset.mem_sdiff] at hx hx'; tauto
  rw [h1, Finset.card_union_of_disjoint h2]; push_cast; ring

lemma A_card_union_inter {n : ℕ} (A B : Finset (Fin n)) :
    ((A ∪ B).card : ℝ) + (A ∩ B).card = A.card + B.card := by
  have := Finset.card_union_add_card_inter A B
  exact_mod_cast this

/-- bound (3) -/
lemma A_core_disj_bound {n : ℕ} {V P R : Finset (Fin n)} (hP : P.Nonempty) {w : ℕ}
    {g : Finset (Fin n) → ℝ} (hg : ∀ S, -1 ≤ g S ∧ g S ≤ (w : ℝ) - 1)
    {A : Finset (Fin n)} (hA : Disjoint A R) :
    -1 ≤ A_nestCore V P R w g A ∧ A_nestCore V P R w g A ≤ (w : ℝ) * A.card := by
  unfold A_nestCore
  rw [if_neg (not_not.mpr hA)]
  by_cases h : P ⊆ A
  · rw [if_neg (not_not.mpr h)]
    have hc : 1 ≤ A.card := by
      obtain ⟨x, hx⟩ := hP
      exact Finset.card_pos.mpr ⟨x, h hx⟩
    have hc' : (1:ℝ) ≤ A.card := by exact_mod_cast hc
    have hw : (0:ℝ) ≤ w := by positivity
    refine ⟨(hg _).1, ?_⟩
    have := (hg (A \ P)).2
    nlinarith
  · rw [if_pos h]
    constructor
    · have : (0:ℝ) ≤ (w : ℝ) * A.card := by positivity
      linarith
    · exact le_rfl

lemma A_core_ge {n : ℕ} {V P R : Finset (Fin n)} (hP : P.Nonempty) {w : ℕ}
    {g : Finset (Fin n) → ℝ} (hg : ∀ S, -1 ≤ g S ∧ g S ≤ (w : ℝ) - 1)
    (A : Finset (Fin n)) : -1 ≤ A_nestCore V P R w g A := by
  by_cases hA : Disjoint A R
  · exact (A_core_disj_bound hP hg hA).1
  · unfold A_nestCore; rw [if_pos hA]
    have : (0:ℝ) ≤ (w : ℝ) * V.card * (V \ A).card := by positivity
    linarith

lemma A_core_submod {n : ℕ} {V P R : Finset (Fin n)} (hP : P.Nonempty) {w : ℕ} (hw : 0 < w)
    {g : Finset (Fin n) → ℝ} (hgs : NonmonotoneSubmod.Shared.Submodular g)
    (hg : ∀ S, -1 ≤ g S ∧ g S ≤ (w : ℝ) - 1)
    {A B : Finset (Fin n)} (hA : A ⊆ V) (hB : B ⊆ V) :
    A_nestCore V P R w g (A ∪ B) + A_nestCore V P R w g (A ∩ B) ≤
      A_nestCore V P R w g A + A_nestCore V P R w g B := by
  -- trivial nested cases
  by_cases hAB : A ⊆ B
  · rw [Finset.union_eq_right.mpr hAB, Finset.inter_eq_left.mpr hAB, add_comm]
  by_cases hBA : B ⊆ A
  · rw [Finset.union_eq_left.mpr hBA, Finset.inter_eq_right.mpr hBA]
  have hBA1 : (1:ℝ) ≤ (B \ A).card := by
    have : (B \ A).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro h; exact hBA (Finset.sdiff_eq_empty_iff_subset.mp h)
    exact_mod_cast Finset.card_pos.mpr this
  have hAB1 : (1:ℝ) ≤ (A \ B).card := by
    have : (A \ B).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro h; exact hAB (Finset.sdiff_eq_empty_iff_subset.mp h)
    exact_mod_cast Finset.card_pos.mpr this
  have hwr : (1:ℝ) ≤ w := by exact_mod_cast hw
  have hV : ((A ∩ B).card : ℝ) + 1 ≤ V.card := by
    have h1 : (A ∩ B).card < B.card := by
      apply Finset.card_lt_card
      refine ⟨Finset.inter_subset_right, ?_⟩
      intro h; exact hBA (fun x hx => (Finset.mem_inter.mp (h hx)).1)
    have h2 : B.card ≤ V.card := Finset.card_le_card hB
    have : (A ∩ B).card + 1 ≤ V.card := by omega
    exact_mod_cast this
  have hV' : ((A ∩ B).card : ℝ) + 1 ≤ V.card := hV
  -- general case analysis
  by_cases hAR : Disjoint A R
  · by_cases hBR : Disjoint B R
    · -- Case 2
      have hUR : Disjoint (A ∪ B) R := Finset.disjoint_union_left.mpr ⟨hAR, hBR⟩
      have hIR : Disjoint (A ∩ B) R := Finset.disjoint_of_subset_left Finset.inter_subset_left hAR
      have hU := A_core_disj_bound (V := V) hP hg hUR
      have hcu := A_card_union_inter A B
      by_cases hPA : P ⊆ A
      · by_cases hPB : P ⊆ B
        · -- 2a
          have hPI : P ⊆ A ∩ B := Finset.subset_inter hPA hPB
          have hPU : P ⊆ A ∪ B := hPA.trans Finset.subset_union_left
          unfold A_nestCore
          rw [if_neg (not_not.mpr hUR), if_neg (not_not.mpr hIR), if_neg (not_not.mpr hAR),
            if_neg (not_not.mpr hBR), if_neg (not_not.mpr hPU), if_neg (not_not.mpr hPI),
            if_neg (not_not.mpr hPA), if_neg (not_not.mpr hPB)]
          have := hgs (A \ P) (B \ P)
          have eu : (A \ P) ∪ (B \ P) = (A ∪ B) \ P := by
            ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
          have ei : (A \ P) ∩ (B \ P) = (A ∩ B) \ P := by
            ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
          rw [eu, ei] at this
          linarith
        · -- 2c
          have hPI : ¬ P ⊆ A ∩ B := fun h => hPB (h.trans Finset.inter_subset_right)
          have hPU : P ⊆ A ∪ B := hPA.trans Finset.subset_union_left
          unfold A_nestCore
          rw [if_neg (not_not.mpr hUR), if_neg (not_not.mpr hIR), if_neg (not_not.mpr hAR),
            if_neg (not_not.mpr hBR), if_neg (not_not.mpr hPU), if_pos hPI,
            if_neg (not_not.mpr hPA), if_pos hPB]
          have h1 := (hg (A \ P)).1
          have h2 := (hg ((A ∪ B) \ P)).2
          have hb : (B.card : ℝ) = (A ∩ B).card + (B \ A).card := by
            have := Finset.card_inter_add_card_sdiff B A
            rw [Finset.inter_comm] at this; exact_mod_cast this.symm
          nlinarith
      · by_cases hPB : P ⊆ B
        · -- 2c symmetric
          have hPI : ¬ P ⊆ A ∩ B := fun h => hPA (h.trans Finset.inter_subset_left)
          have hPU : P ⊆ A ∪ B := hPB.trans Finset.subset_union_right
          unfold A_nestCore
          rw [if_neg (not_not.mpr hUR), if_neg (not_not.mpr hIR), if_neg (not_not.mpr hAR),
            if_neg (not_not.mpr hBR), if_neg (not_not.mpr hPU), if_pos hPI,
            if_pos hPA, if_neg (not_not.mpr hPB)]
          have h1 := (hg (B \ P)).1
          have h2 := (hg ((A ∪ B) \ P)).2
          have ha : (A.card : ℝ) = (A ∩ B).card + (A \ B).card := by
            have := Finset.card_inter_add_card_sdiff A B
            exact_mod_cast this.symm
          nlinarith
        · -- 2b
          have hPI : ¬ P ⊆ A ∩ B := fun h => hPA (h.trans Finset.inter_subset_left)
          have e1 : A_nestCore V P R w g (A ∩ B) = (w : ℝ) * (A ∩ B).card := by
            unfold A_nestCore; rw [if_neg (not_not.mpr hIR), if_pos hPI]
          have e2 : A_nestCore V P R w g A = (w : ℝ) * A.card := by
            unfold A_nestCore; rw [if_neg (not_not.mpr hAR), if_pos hPA]
          have e3 : A_nestCore V P R w g B = (w : ℝ) * B.card := by
            unfold A_nestCore; rw [if_neg (not_not.mpr hBR), if_pos hPB]
          rw [e1, e2, e3]
          nlinarith [hU.2]
    · -- Case 1 with B meeting R
      have hUR : ¬ Disjoint (A ∪ B) R := fun h => hBR (Finset.disjoint_of_subset_left
        Finset.subset_union_right h)
      have hIR : Disjoint (A ∩ B) R := Finset.disjoint_of_subset_left Finset.inter_subset_left hAR
      have hI := A_core_disj_bound (V := V) hP hg hIR
      have hAge := A_core_ge (V := V) (R := R) hP hg A
      have e1 : A_nestCore V P R w g (A ∪ B) = (w : ℝ) * V.card * (V \ (A ∪ B)).card := by
        unfold A_nestCore; rw [if_pos hUR]
      have e2 : A_nestCore V P R w g B = (w : ℝ) * V.card * (V \ B).card := by
        unfold A_nestCore; rw [if_pos hBR]
      have hcB := A_card_sdiff_union hB hA
      rw [Finset.union_comm B A] at hcB
      rw [e1, e2, hcB]
      have hVc : (0:ℝ) ≤ V.card := by positivity
      have hwV : (0:ℝ) ≤ (w : ℝ) * V.card := by positivity
      have k1 : (w : ℝ) * V.card ≤ (w : ℝ) * V.card * (A \ B).card := by nlinarith
      have k2 : (w : ℝ) * (A ∩ B).card ≤ (w : ℝ) * (V.card - 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      nlinarith [hI.2]
  · -- Case 1 with A meeting R
    have hUR : ¬ Disjoint (A ∪ B) R := fun h => hAR (Finset.disjoint_of_subset_left
      Finset.subset_union_left h)
    have e1 : A_nestCore V P R w g (A ∪ B) = (w : ℝ) * V.card * (V \ (A ∪ B)).card := by
      unfold A_nestCore; rw [if_pos hUR]
    have e2 : A_nestCore V P R w g A = (w : ℝ) * V.card * (V \ A).card := by
      unfold A_nestCore; rw [if_pos hAR]
    have hcA := A_card_sdiff_union hA hB
    by_cases hIR : Disjoint (A ∩ B) R
    · have hI := A_core_disj_bound (V := V) hP hg hIR
      have hBge := A_core_ge (V := V) (R := R) hP hg B
      rw [e1, e2, hcA]
      have hVc : (0:ℝ) ≤ V.card := by positivity
      have hwV : (0:ℝ) ≤ (w : ℝ) * V.card := by positivity
      have k1 : (w : ℝ) * V.card ≤ (w : ℝ) * V.card * (B \ A).card := by nlinarith
      have k2 : (w : ℝ) * (A ∩ B).card ≤ (w : ℝ) * (V.card - 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      nlinarith [hI.2]
    · have hBR : ¬ Disjoint B R := fun h => hIR (Finset.disjoint_of_subset_left
        Finset.inter_subset_right h)
      have e3 : A_nestCore V P R w g (A ∩ B) = (w : ℝ) * V.card * (V \ (A ∩ B)).card := by
        unfold A_nestCore; rw [if_pos hIR]
      have e4 : A_nestCore V P R w g B = (w : ℝ) * V.card * (V \ B).card := by
        unfold A_nestCore; rw [if_pos hBR]
      rw [e1, e2, e3, e4, hcA, A_card_sdiff_inter hA hB]
      ring_nf; exact le_refl _

/-- range bound of the core on subsets of `V`. -/
lemma A_core_range {n : ℕ} {V P R : Finset (Fin n)} (hP : P.Nonempty) (hR : R.Nonempty)
    (hRV : R ⊆ V) {w : ℕ}
    {g : Finset (Fin n) → ℝ} (hg : ∀ S, -1 ≤ g S ∧ g S ≤ (w : ℝ) - 1)
    {A : Finset (Fin n)} (hA : A ⊆ V) :
    -1 ≤ A_nestCore V P R w g A ∧
      A_nestCore V P R w g A ≤ (w : ℝ) * V.card * ((V.card : ℝ) - 1) := by
  refine ⟨A_core_ge hP hg A, ?_⟩
  have hw : (0:ℝ) ≤ w := by positivity
  have hV1 : 1 ≤ V.card := by
    obtain ⟨x, hx⟩ := hR; exact Finset.card_pos.mpr ⟨x, hRV hx⟩
  have hV1' : (1:ℝ) ≤ V.card := by exact_mod_cast hV1
  by_cases hAR : Disjoint A R
  · have h := (A_core_disj_bound (V := V) hP hg hAR).2
    have hc : A.card + 1 ≤ V.card := by
      have : A ∪ R ⊆ V := Finset.union_subset hA hRV
      have h2 := Finset.card_le_card this
      rw [Finset.card_union_of_disjoint hAR] at h2
      have : 1 ≤ R.card := Finset.card_pos.mpr hR
      omega
    have hc' : (A.card : ℝ) + 1 ≤ V.card := by exact_mod_cast hc
    have : (w : ℝ) * A.card ≤ (w : ℝ) * ((V.card : ℝ) - 1) := by
      apply mul_le_mul_of_nonneg_left _ hw; linarith
    have : (w : ℝ) * ((V.card : ℝ) - 1) ≤ (w : ℝ) * V.card * ((V.card : ℝ) - 1) := by
      have h0 : (0:ℝ) ≤ (w : ℝ) * ((V.card : ℝ) - 1) := by
        apply mul_nonneg hw; linarith
      nlinarith
    linarith
  · unfold A_nestCore; rw [if_pos hAR]
    have hA1 : 1 ≤ A.card := by
      rw [Finset.not_disjoint_iff] at hAR
      obtain ⟨x, hx, -⟩ := hAR; exact Finset.card_pos.mpr ⟨x, hx⟩
    have hc : ((V \ A).card : ℝ) ≤ (V.card : ℝ) - 1 := by
      rw [Finset.card_sdiff_of_subset hA]
      have : A.card ≤ V.card := Finset.card_le_card hA
      push_cast [this]; have : (1:ℝ) ≤ A.card := by exact_mod_cast hA1
      linarith
    have h0 : (0:ℝ) ≤ (w : ℝ) * V.card := by positivity
    exact mul_le_mul_of_nonneg_left hc h0

/-- General nesting lemma: `h S = core (S ∩ V)`. -/
theorem A_nest_general {n : ℕ} {V P R : Finset (Fin n)} (hP : P.Nonempty) (hR : R.Nonempty)
    (hRV : R ⊆ V) {w : ℕ} (hw : 0 < w)
    {g : Finset (Fin n) → ℝ} (hgs : NonmonotoneSubmod.Shared.Submodular g)
    (hg : ∀ S, -1 ≤ g S ∧ g S ≤ (w : ℝ) - 1) :
    NonmonotoneSubmod.Shared.Submodular (fun S => A_nestCore V P R w g (S ∩ V)) ∧
    ∀ S, -1 ≤ A_nestCore V P R w g (S ∩ V) ∧
      A_nestCore V P R w g (S ∩ V) ≤ (w : ℝ) * V.card * ((V.card : ℝ) - 1) := by
  refine ⟨fun S T => ?_, fun S => A_core_range hP hR hRV hg Finset.inter_subset_right⟩
  simp only
  rw [Finset.union_inter_distrib_right, Finset.inter_inter_distrib_right]
  exact A_core_submod hP hw hgs hg Finset.inter_subset_right Finset.inter_subset_right

end SQ
end SFMQueryLower.EmptyMin

open SFMQueryLower.EmptyMin SFMQueryLower.EmptyMin.SQ in
theorem solution (n : ℕ) (P R : Finset (Fin n))
    (hP : P.Nonempty) (hR : R.Nonempty) (hPR : Disjoint P R)
    (w : ℕ) (hw : 0 < w) (g : Finset (InnerGround P R) → ℝ)
    (hg : NonmonotoneSubmod.Shared.Submodular g)
    (hgrange : ∀ S, -1 ≤ g S ∧ g S ≤ (w : ℝ) - 1) :
    NonmonotoneSubmod.Shared.Submodular (nest P R w g) ∧
      ∀ S : Finset (Fin n), -1 ≤ nest P R w g S ∧
        nest P R w g S ≤ (w : ℝ) * n * ((n : ℝ) - 1) := by
  classical
  set g' : Finset (Fin n) → ℝ := fun X => g (innerQuery P R X) with hg'
  have hg's : NonmonotoneSubmod.Shared.Submodular g' := by
    intro S T
    simp only [hg']
    have e1 : innerQuery P R (S ∪ T) = innerQuery P R S ∪ innerQuery P R T := by
      ext x; simp [innerQuery]
    have e2 : innerQuery P R (S ∩ T) = innerQuery P R S ∩ innerQuery P R T := by
      ext x; simp [innerQuery]
    rw [e1, e2]; exact hg _ _
  have hg'r : ∀ S, -1 ≤ g' S ∧ g' S ≤ (w : ℝ) - 1 := fun S => hgrange _
  have key : ∀ S, nest P R w g S = A_nestCore Finset.univ P R w g' (S ∩ Finset.univ) := by
    intro S
    rw [Finset.inter_univ]
    unfold nest A_nestCore
    have hc : ((Finset.univ : Finset (Fin n)).card : ℝ) = n := by simp
    rw [hc]
    split_ifs with h1 h2
    all_goals first
      | rfl
      | (show g _ = g _
         congr 1
         ext x
         simp only [innerQuery, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
         have := x.2
         simp only [Finset.mem_union, not_or] at this
         tauto)
  have hgen := A_nest_general (V := Finset.univ) hP hR (Finset.subset_univ _) hw hg's hg'r
  have hc : ((Finset.univ : Finset (Fin n)).card : ℝ) = n := by simp
  rw [hc] at hgen
  refine ⟨?_, fun S => by rw [key]; exact hgen.2 S⟩
  intro S T
  rw [key, key, key, key]
  exact hgen.1 S T
