-- Prove2me | solution 1 for FoundationsML.MultiClass.erc_add_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T22:07:43.093509+00:00
-- url     : https://prove2.me/submissions/0c0bc6bb-19e8-47a7-aae5-b1ec0a393c20

import Definitions.hex_8e.hex_2d.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2

open FoundationsML.MultiClass

namespace AddERC

lemma avg_abs_le {m : ℕ} (hm : 0 < m) (c : Fin m → ℝ) (M : ℝ) (h : ∀ i, |c i| ≤ M) :
    |(1 / (m : ℝ)) * ∑ i, c i| ≤ M := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / m)]
  calc 1 / (m : ℝ) * |∑ i, c i| ≤ 1 / (m : ℝ) * ∑ _i : Fin m, M := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h i)
    _ = M := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp


lemma avg_bdd {Z : Type*} {m : ℕ} (F : Set (Z → ℝ)) (S : Fin m → Z) (M : ℝ)
    (hFb : ∀ f ∈ F, ∀ i, |f (S i)| ≤ M) (σ : Fin m → Bool) :
    BddAbove ((fun g : Z → ℝ =>
      (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g (S i)) '' F) := by
  refine ⟨|M|, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  · refine le_trans (le_abs_self _) (avg_abs_le hm _ |M| fun i => ?_)
    rw [abs_mul]
    have h1 : |(if σ i then (1 : ℝ) else -1)| = 1 := by split_ifs <;> simp
    rw [h1, one_mul]
    exact (hFb g hg i).trans (le_abs_self M)

end AddERC

open AddERC in
theorem solution {Z : Type*} {m : ℕ} (F G : Set (Z → ℝ)) (hF : F.Nonempty) (hG : G.Nonempty)
    (S : Fin m → Z) (M : ℝ) (hFb : ∀ f ∈ F, ∀ i, |f (S i)| ≤ M)
    (hGb : ∀ g ∈ G, ∀ i, |g (S i)| ≤ M) :
    EmpiricalRademacherComplexity (Set.image2 (fun f g : Z → ℝ => fun z => f z + g z) F G) S
      ≤ EmpiricalRademacherComplexity F S + EmpiricalRademacherComplexity G S := by
  unfold EmpiricalRademacherComplexity
  rw [← mul_add, ← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro σ _
  apply csSup_le ((hF.image2 hG).image _)
  rintro _ ⟨_, ⟨f, hf, g, hg, rfl⟩, rfl⟩
  have e : (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * (f (S i) + g (S i))
      = (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * f (S i)
        + (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g (S i) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    simp_rw [mul_add]
  simp only
  rw [e]
  exact add_le_add (le_csSup (avg_bdd F S M hFb σ) ⟨f, hf, rfl⟩)
    (le_csSup (avg_bdd G S M hGb σ) ⟨g, hg, rfl⟩)
