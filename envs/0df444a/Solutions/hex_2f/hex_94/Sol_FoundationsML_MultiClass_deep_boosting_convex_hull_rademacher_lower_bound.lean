-- Prove2me | solution 1 for FoundationsML.MultiClass.deep_boosting_convex_hull_rademacher_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:31:56.673133+00:00
-- url     : https://prove2.me/submissions/918d2934-43e1-4796-a2df-e04da78a9891

import Mathlib
import Definitions.hex_8e.hex_2d.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2

open FoundationsML.MultiClass

open Finset in
theorem solution {Z : Type*} {m p T : ℕ} (hp : 1 < p) (H : Fin p → Set (Z → ℝ))
    (hne : ∀ k, (H k).Nonempty) (hbd : ∀ k, ∀ h ∈ H k, ∀ z, 0 ≤ h z ∧ h z ≤ 1) (S : Fin m → Z) :
    EmpiricalRademacherComplexity (convexHull ℝ (⋃ k, H k)) S =
      EmpiricalRademacherComplexity (⋃ k, H k) S ∧
    (∀ k, EmpiricalRademacherComplexity (H k) S ≤ EmpiricalRademacherComplexity (⋃ k, H k) S) ∧
    (∀ (α : Fin T → ℝ) (kt : Fin T → Fin p), (∀ t, 0 ≤ α t) → ∑ t, α t = 1 →
      ∑ t, α t * EmpiricalRademacherComplexity (H (kt t)) S ≤
        univ.sup' (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
          (fun k => EmpiricalRademacherComplexity (H k) S) ∧
      univ.sup' (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
          (fun k => EmpiricalRademacherComplexity (H k) S) ≤
        EmpiricalRademacherComplexity (convexHull ℝ (⋃ k, H k)) S) := by
  set U : Set (Z → ℝ) := ⋃ k, H k with hU
  let Lf : (Fin m → Bool) → (Z → ℝ) → ℝ := fun σ g =>
    (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g (S i)
  have hUne : U.Nonempty := by
    obtain ⟨h, hh⟩ := hne ⟨0, by omega⟩; exact ⟨h, Set.mem_iUnion.2 ⟨_, hh⟩⟩
  have hLbd : ∀ σ, ∀ g ∈ U, Lf σ g ≤ 1 := by
    intro σ g hg
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hg
    simp only [Lf]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp
    · have hmR : (0 : ℝ) < m := by exact_mod_cast hm
      have : ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g (S i) ≤ ∑ _i : Fin m, (1 : ℝ) := by
        apply sum_le_sum; intro i _
        have := hbd k g hk (S i)
        split_ifs <;> linarith
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
      rw [div_mul_eq_mul_div, one_mul, div_le_one hmR]; exact this
  have hconvL : ∀ σ (c : ℝ), Convex ℝ {g : Z → ℝ | Lf σ g ≤ c} := by
    intro σ c g1 h1 g2 h2 a b ha hb hab
    simp only [Set.mem_ofPred_eq, Lf] at *
    have : (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * (a • g1 + b • g2) (S i) =
        a * ((1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g1 (S i)) +
        b * ((1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g2 (S i)) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl; intro i _; ring
    rw [this]
    have e1 := mul_le_mul_of_nonneg_left h1 ha
    have e2 := mul_le_mul_of_nonneg_left h2 hb
    have : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith
  have hbddU : ∀ σ, BddAbove (Lf σ '' U) := fun σ => ⟨1, by
    rintro _ ⟨g, hg, rfl⟩; exact hLbd σ g hg⟩
  have hsupeq : ∀ σ, sSup (Lf σ '' convexHull ℝ U) = sSup (Lf σ '' U) := by
    intro σ
    have hsub : convexHull ℝ U ⊆ {g | Lf σ g ≤ sSup (Lf σ '' U)} :=
      convexHull_min (fun g hg => le_csSup (hbddU σ) ⟨g, hg, rfl⟩) (hconvL σ _)
    apply le_antisymm
    · apply csSup_le ((hUne.mono (subset_convexHull ℝ U)).image _)
      rintro _ ⟨g, hg, rfl⟩; exact hsub hg
    · apply csSup_le_csSup ⟨sSup (Lf σ '' U), by rintro _ ⟨g, hg, rfl⟩; exact hsub hg⟩
        (hUne.image _) (Set.image_mono (subset_convexHull ℝ U))
  have h1 : EmpiricalRademacherComplexity (convexHull ℝ U) S = EmpiricalRademacherComplexity U S := by
    unfold EmpiricalRademacherComplexity
    congr 1; apply sum_congr rfl; intro σ _; exact hsupeq σ
  have h2 : ∀ k, EmpiricalRademacherComplexity (H k) S ≤ EmpiricalRademacherComplexity U S := by
    intro k
    unfold EmpiricalRademacherComplexity
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sum_le_sum; intro σ _
    exact csSup_le_csSup (hbddU σ) ((hne k).image _)
      (Set.image_mono (Set.subset_iUnion H k))
  refine ⟨h1, h2, ?_⟩
  intro α kt hα hs
  constructor
  · calc ∑ t, α t * EmpiricalRademacherComplexity (H (kt t)) S
        ≤ ∑ t, α t * univ.sup' (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
            (fun k => EmpiricalRademacherComplexity (H k) S) := by
          apply sum_le_sum; intro t _
          exact mul_le_mul_of_nonneg_left
            (le_sup' (fun k => EmpiricalRademacherComplexity (H k) S) (mem_univ (kt t))) (hα t)
      _ = _ := by rw [← sum_mul, hs, one_mul]
  · rw [h1]
    exact sup'_le _ _ (fun k _ => h2 k)
