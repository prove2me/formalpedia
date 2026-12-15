-- Prove2me | solution 1 for MinrankTW.support_doubling
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:03:35.93283+00:00
-- url     : https://prove2.me/submissions/9b28c2e3-71fe-48a4-b602-dafae2fe7d6a

import Mathlib
import Definitions.hex_41.hex_9a.Def_RobertsonSeymour1986_GM5_IsTreeDecomposition
import Definitions.hex_13.hex_46.Def_MinrankTW_Fits
import Definitions.hex_79.hex_a3.Def_MinrankTW_IsNormalizedFit
import Definitions.hex_b4.hex_99.Def_MinrankTW_fitCount
import Definitions.hex_f0.hex_d8.Def_MinrankTW_IsCompletion
import Definitions.hex_bf.hex_cb.Def_MinrankTW_supportGraph
import Definitions.hex_12.hex_19.Def_MinrankTW_completionCount
import Definitions.hex_b2.hex_08.Def_MinrankTW_graphConstraints

open MinrankTW

theorem sd_compl (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (n : ℕ) (G : SimpleGraph (Fin n)) (M : Matrix (Fin n) (Fin n) F) :
    IsCompletion (graphConstraints F G) M ↔ IsNormalizedFit G M := by
  classical
  unfold IsCompletion IsNormalizedFit Fits graphConstraints
  constructor
  · intro h
    have hd : ∀ i, M i i = 1 := fun i => by simpa using h i i
    refine ⟨⟨fun i => by rw [hd i]; exact one_ne_zero, fun i j hij hadj => ?_⟩, hd⟩
    have := h i j
    simpa [hij, hadj] using this
  · rintro ⟨⟨_, h2⟩, hd⟩ i j
    by_cases hij : i = j
    · subst hij; simp [hd i]
    · by_cases hadj : G.Adj i j
      · simp [hij, hadj]
      · simp [hij, hadj, h2 i j hij hadj]

theorem sd_edge (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (n : ℕ) (G : SimpleGraph (Fin n)) (i j : Fin n)
    (h : ∃ a ∈ graphConstraints F G i j, a ≠ 0) : i = j ∨ G.Adj i j := by
  classical
  unfold graphConstraints at h
  by_cases hij : i = j
  · exact Or.inl hij
  · by_cases hadj : G.Adj i j
    · exact Or.inr hadj
    · exfalso
      obtain ⟨a, ha, ha0⟩ := h
      simp [hij, hadj] at ha
      exact ha0 ha

theorem solution (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    (∀ (n : ℕ) (T : Type) (G : SimpleGraph (Fin n)) (t : SimpleGraph T) (X : T → Finset (Fin n))
      (w : ℕ), RobertsonSeymour1986.GM5.IsTreeDecomposition G t X → (∀ s, (X s).card ≤ w + 1) →
      RobertsonSeymour1986.GM5.IsTreeDecomposition (supportGraph (graphConstraints F G)) t
          (fun s => (X s).disjSum (X s)) ∧
        ∀ s, ((X s).disjSum (X s)).card ≤ 2 * w + 2) ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (M : Matrix (Fin n) (Fin n) F),
      IsCompletion (graphConstraints F G) M ↔ IsNormalizedFit G M) ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (j : ℕ),
      completionCount (graphConstraints F G) j = fitCount F G j) ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (M : Matrix (Fin n) (Fin n) F),
      Fits G M → ∃ M' : Matrix (Fin n) (Fin n) F, IsNormalizedFit G M' ∧ M'.rank = M.rank) ∧
    ∀ w : ℕ, (2 * w + 2) ^ 2 / 4 = (w + 1) ^ 2 := by
  refine ⟨?_, sd_compl F, ?_, ?_, ?_⟩
  · rintro n T G t X w ⟨htree, hcov, hedge, hpath⟩ hcard
    refine ⟨⟨htree, ?_, ?_, ?_⟩, ?_⟩
    · rintro (v | v)
      · obtain ⟨s, hs⟩ := hcov v
        exact ⟨s, by simp [hs]⟩
      · obtain ⟨s, hs⟩ := hcov v
        exact ⟨s, by simp [hs]⟩
    · intro x y hxy
      have key : ∀ i j : Fin n, (∃ a ∈ graphConstraints F G i j, a ≠ 0) →
          ∃ s, i ∈ X s ∧ j ∈ X s := by
        intro i j h
        rcases sd_edge F n G i j h with rfl | hadj
        · obtain ⟨s, hs⟩ := hcov i
          exact ⟨s, hs, hs⟩
        · exact hedge i j hadj
      unfold supportGraph at hxy
      rw [SimpleGraph.fromRel_adj] at hxy
      rcases hxy.2 with ⟨i, j, rfl, rfl, h⟩ | ⟨i, j, rfl, rfl, h⟩
      · obtain ⟨s, h1, h2⟩ := key i j h
        exact ⟨s, by simp [h1], by simp [h2]⟩
      · obtain ⟨s, h1, h2⟩ := key i j h
        exact ⟨s, by simp [h2], by simp [h1]⟩
    · intro s s' s'' p hp hs' v hv
      rw [Finset.mem_inter] at hv
      rcases v with v | v
      · simp only [Finset.inl_mem_disjSum] at hv ⊢
        exact hpath s s' s'' p hp hs' (Finset.mem_inter.2 hv)
      · simp only [Finset.inr_mem_disjSum] at hv ⊢
        exact hpath s s' s'' p hp hs' (Finset.mem_inter.2 hv)
    · intro s
      rw [Finset.card_disjSum]
      have := hcard s
      omega
  · intro n G j
    unfold completionCount fitCount
    exact Nat.card_congr (Equiv.subtypeEquivRight fun M => by rw [sd_compl])
  · rintro n G M ⟨hd, hz⟩
    classical
    refine ⟨Matrix.diagonal (fun i => (M i i)⁻¹) * M, ⟨⟨fun i => ?_, fun i j hij hadj => ?_⟩, fun i => ?_⟩, ?_⟩
    · rw [Matrix.diagonal_mul, inv_mul_cancel₀ (hd i)]; exact one_ne_zero
    · rw [Matrix.diagonal_mul, hz i j hij hadj, mul_zero]
    · rw [Matrix.diagonal_mul, inv_mul_cancel₀ (hd i)]
    · apply Matrix.rank_mul_eq_right_of_isUnit_det
      rw [Matrix.det_diagonal]
      exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hd i))
  · intro w
    have : (2 * w + 2) ^ 2 = 4 * (w + 1) ^ 2 := by ring
    rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
