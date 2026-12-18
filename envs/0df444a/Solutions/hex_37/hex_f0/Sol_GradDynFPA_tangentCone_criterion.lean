-- Prove2me | solution 1 for GradDynFPA.tangentCone_criterion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:42:35.959365+00:00
-- url     : https://prove2.me/submissions/13197e17-e74b-45d3-ab92-b2f6e3240a86

import Mathlib
import Definitions.hex_d8.hex_c2.Def_GradDynFPA_mixedUtil
import Definitions.hex_ef.hex_53.Def_GradDynFPA_EliminatesViaPotential

open GradDynFPA Finset

/-- A small positive step keeps a non-negative vector non-negative along `v`. -/
lemma tc_delta {κ : Type*} [Fintype κ] (y v : κ → ℝ) (hy : ∀ a, 0 ≤ y a)
    (hv : ∀ a, v a < 0 → 0 < y a) : ∃ δ : ℝ, 0 < δ ∧ ∀ a, 0 ≤ y a + δ * v a := by
  classical
  set P := univ.filter (fun a => 0 < y a)
  set V : ℝ := 1 + ∑ a, |v a|
  have hV : 0 < V := by positivity
  by_cases hP : P.Nonempty
  · obtain ⟨a0, ha0, hmin⟩ := exists_min_image P y hP
    have hm : 0 < y a0 := (mem_filter.1 ha0).2
    refine ⟨y a0 / V, div_pos hm hV, fun a => ?_⟩
    by_cases hva : v a < 0
    · have hya := hv a hva
      have h1 : y a0 ≤ y a := hmin a (mem_filter.2 ⟨mem_univ _, hya⟩)
      have h2 : |v a| ≤ V := by
        have := single_le_sum (f := fun a => |v a|) (fun b _ => abs_nonneg (v b)) (mem_univ a)
        linarith
      have h3 : y a0 / V * (-v a) ≤ y a0 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hV]
        have : -v a = |v a| := by rw [abs_of_neg hva]
        rw [this]
        exact mul_le_mul_of_nonneg_left h2 hm.le
      nlinarith
    · push Not at hva
      have := hy a
      have : 0 ≤ y a0 / V * v a := mul_nonneg (div_pos hm hV).le hva
      linarith
  · refine ⟨1, one_pos, fun a => ?_⟩
    by_cases hva : v a < 0
    · exact absurd ⟨a, mem_filter.2 ⟨mem_univ _, hv a hva⟩⟩ hP
    · push Not at hva; linarith [hy a]

theorem solution :
    (∀ {α : Type*} [Fintype α] [DecidableEq α] (y v : α → ℝ), y ∈ stdSimplex ℝ α →
      ∑ a, v a = 0 → (∀ a, y a = 0 → 0 ≤ v a) →
      v ∈ tangentCone (stdSimplex ℝ α) y) ∧
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
      [∀ i, DecidableEq (A i)] (x v : Profile A), x ∈ mixedProfiles A →
      (∀ i, ∑ a, v i a = 0) → (∀ i a, x i a = 0 → 0 ≤ v i a) →
      v ∈ tangentCone (mixedProfiles A) x) := by
  constructor
  · intro α _ _ y v hy hsum hnn
    obtain ⟨δ, hδ, hpos⟩ := tc_delta y v hy.1 (fun a hva => by
      rcases (hy.1 a).lt_or_eq with h | h
      · exact h
      · exact absurd (hnn a h.symm) (not_le.2 hva))
    apply subset_closure
    refine ⟨y + δ • v, ⟨fun a => by simpa using hpos a, ?_⟩, 1 / δ, by positivity, ?_⟩
    · simp [sum_add_distrib, ← mul_sum, hsum, hy.2]
    · funext a; simp; field_simp
  · intro ι _ _ A _ _ x v hx hsum hnn
    obtain ⟨δ, hδ, hpos⟩ := tc_delta (fun p : (Σ i, A i) => x p.1 p.2) (fun p => v p.1 p.2)
      (fun p => (hx p.1).1 p.2) (fun p hva => by
        rcases ((hx p.1).1 p.2).lt_or_eq with h | h
        · exact h
        · exact absurd (hnn p.1 p.2 h.symm) (not_le.2 hva))
    apply subset_closure
    refine ⟨x + δ • v, fun i => ⟨fun a => by simpa using hpos ⟨i, a⟩, ?_⟩, 1 / δ, by positivity, ?_⟩
    · simp [sum_add_distrib, ← mul_sum, hsum i, (hx i).2]
    · funext i a; simp; field_simp
