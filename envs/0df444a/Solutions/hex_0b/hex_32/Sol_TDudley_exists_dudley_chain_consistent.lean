-- Prove2me | solution 1 for TDudley.exists_dudley_chain_consistent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:08:43.72895+00:00
-- url     : https://prove2.me/submissions/9accf44e-8e73-4d22-83e3-a23127fc67f2

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
import Theorems.hex_bb.hex_79.Thm_TDudley_IsSubsetENet_of_exists_dist
import Theorems.hex_4a.hex_b8.Thm_TDudley_IsSubsetENet_exists_near
import Theorems.hex_25.hex_aa.Thm_TDudley_exists_dudley_chain
import Theorems.hex_4b.hex_a8.Thm_TDudley_subsetENetCard_antitoneOn_Ioc
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm


set_option autoImplicit false
open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric Real Topology
variable {α : Type*} [PseudoMetricSpace α]
open TDudley
namespace TDudley
theorem _root_.solution
  {α : Type*} [PseudoMetricSpace α]
  {T : Set α} {U : Set α}
  (hU_subset : U ⊆ T)
  (hU_finite : U.Finite)
  (D : ℝ) (hD : 0 < D) (δ : ℝ)
  (L : ℕ)
  (epsilon : ℕ → ℝ)
  (h_eps : ∀ m, epsilon m = D * 2 ^ (-(m : ℝ)))
  (h_L_def : L = Nat.ceil (Real.logb 2 (D / δ)))
  (h_finite_covering : ∀ m < L, ∃ u, u.Finite ∧ IsSubsetENet T u (epsilon m))
  (h_T_nonempty : T.Nonempty)
  (h_finite_cov : ∀ ε > 0, ∃ u : Set α, u.Finite ∧ IsSubsetENet T u ε)
  : ∃ (U_seq : ℕ → Set α) (pi_map : ℕ → α → α),
    (∀ m, (U_seq m).Finite) ∧
    (∀ m, U_seq m ⊆ T) ∧
    (U_seq L = U) ∧
    (∀ m < L, (U_seq m).ncard = subsetENetCard T (epsilon m)) ∧
    (∀ m < L, IsSubsetENet T (U_seq m) (epsilon m)) ∧
    (∀ m < L, ∀ u ∈ U_seq (m + 1), pi_map m u ∈ U_seq m ∧ dist u (pi_map m u) ≤ epsilon m) ∧
    (∀ m, m + 1 < L → subsetENetCard T (epsilon (m + 1)) = 1 →
      ∀ u ∈ U_seq (m + 1), pi_map m u = u) := by
  obtain ⟨U_seq₀, pi_map₀, hUf₀, hUs₀, hUL₀, hUn₀, hUc₀, hUp₀⟩ :=
    exists_dudley_chain hU_subset hU_finite D δ L epsilon h_L_def h_finite_covering
  by_cases h_no_sing : ∀ m, m < L → subsetENetCard T (epsilon m) ≠ 1
  · exact ⟨U_seq₀, pi_map₀, hUf₀, hUs₀, hUL₀, hUn₀, hUc₀, hUp₀,
      fun m hm hN => absurd hN (h_no_sing (m + 1) hm)⟩
  · push Not at h_no_sing
    obtain ⟨m₀, hm₀_lt, hm₀_eq⟩ := h_no_sing
    have h_eps_pos : ∀ m, 0 < epsilon m := fun m => by simp [h_eps]; positivity
    have h_eps_le_D : ∀ m, epsilon m ≤ D := fun m => by
      simp only [h_eps]
      exact mul_le_of_le_one_right hD.le (by
        rw [Real.rpow_le_one_iff_of_pos (by norm_num : (0:ℝ) < 2)]
        left; exact ⟨by linarith, by norm_num⟩)
    have h_eps_antitone : ∀ m₁ m₂, m₁ ≤ m₂ → epsilon m₂ ≤ epsilon m₁ := fun m₁ m₂ h => by
      simp only [h_eps]
      exact mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
          (by simp only [neg_le_neg_iff]; exact_mod_cast h))
        hD.le
    set S := (Finset.range L).filter (fun m => subsetENetCard T (epsilon m) = 1)
    have hS_ne : S.Nonempty :=
      ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm₀_lt, hm₀_eq⟩⟩
    set M := S.max' hS_ne
    have hM_mem : M ∈ S := Finset.max'_mem S hS_ne
    have hM_lt : M < L := Finset.mem_range.mp ((Finset.filter_subset _ _) hM_mem)
    have hM_eq : subsetENetCard T (epsilon M) = 1 := (Finset.mem_filter.mp hM_mem).2
    have h_all_sing : ∀ m, m ≤ M → m < L → subsetENetCard T (epsilon m) = 1 := by
      intro m hm hm_lt
      have h_le : subsetENetCard T (epsilon m) ≤ 1 :=
        hM_eq ▸ subsetENetCard_antitoneOn_Ioc h_finite_cov
          ⟨h_eps_pos M, h_eps_le_D M⟩ ⟨h_eps_pos m, h_eps_le_D m⟩ (h_eps_antitone m M hm)
      have h_ge : 0 < subsetENetCard T (epsilon m) := by
        rw [← hUn₀ m hm_lt]
        obtain ⟨t, ht⟩ := h_T_nonempty
        obtain ⟨u, hu, _⟩ := IsSubsetENet.exists_near (hUc₀ m hm_lt) ht
        exact Set.ncard_pos (hUf₀ m) |>.mpr ⟨u, hu⟩
      omega
    have hM_max : ∀ m, M < m → m < L → subsetENetCard T (epsilon m) ≠ 1 := by
      intro m hMm hm hm_eq
      exact absurd (Finset.le_max' S m (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hm, hm_eq⟩)) (not_le.mpr hMm)
    obtain ⟨cstar, hcstar_eq⟩ : ∃ c, U_seq₀ M = {c} :=
      Set.ncard_eq_one.mp (by rw [hUn₀ M hM_lt, hM_eq])
    have hcstar_mem : cstar ∈ U_seq₀ M := hcstar_eq ▸ Set.mem_singleton cstar
    have hcstar_T : cstar ∈ T := hUs₀ M hcstar_mem
    have hcstar_cov : ∀ t ∈ T, dist t cstar ≤ epsilon M := by
      intro t ht
      obtain ⟨y, hy, hd⟩ := IsSubsetENet.exists_near (hUc₀ M hM_lt) ht
      rw [hcstar_eq, Set.mem_singleton_iff] at hy; rwa [hy] at hd
    refine ⟨fun m => if m ≤ M then {cstar} else U_seq₀ m,
            fun m u => if m ≤ M then cstar else pi_map₀ m u,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · 
      intro m; dsimp only; split_ifs <;> [exact Set.finite_singleton _; exact hUf₀ m]
    · 
      intro m; dsimp only; split_ifs
      · exact Set.singleton_subset_iff.mpr hcstar_T
      · exact hUs₀ m
    · 
      dsimp only; rw [if_neg (not_le.mpr hM_lt)]; exact hUL₀
    · 
      intro m hm; dsimp only; split_ifs with h
      · rw [Set.ncard_singleton]; exact (h_all_sing m h hm).symm
      · exact hUn₀ m hm
    · 
      intro m hm; dsimp only; split_ifs with h
      · exact IsSubsetENet.of_exists_dist (Set.finite_singleton cstar)
          (Set.singleton_subset_iff.mpr hcstar_T)
          (fun x hx => ⟨cstar, Set.mem_singleton _,
            le_trans (hcstar_cov x hx) (h_eps_antitone m M h)⟩)
      · exact hUc₀ m hm
    · 
      intro m hm u hu; dsimp only at hu ⊢
      by_cases hm_le : m ≤ M
      · simp only [if_pos hm_le]
        constructor
        · exact Set.mem_singleton cstar
        · by_cases hm1_le : m + 1 ≤ M
          · simp only [if_pos hm1_le] at hu
            rw [Set.mem_singleton_iff.mp hu, dist_self]; exact (h_eps_pos m).le
          · simp only [if_neg hm1_le] at hu
            have hm_eq_M : m = M := by omega
            rw [hm_eq_M] at hu ⊢; exact hcstar_cov u (hUs₀ (M + 1) hu)
      · simp only [if_neg hm_le]
        have hm1_gt : ¬(m + 1 ≤ M) := fun h => hm_le (by omega)
        simp only [if_neg hm1_gt] at hu; exact hUp₀ m hm u hu
    · 
      intro m hm hN u hu; dsimp only at hu ⊢
      have hm1_le_M : m + 1 ≤ M := by
        by_contra h; push Not at h; exact hM_max (m + 1) h hm hN
      simp only [if_pos (show m ≤ M by omega), if_pos hm1_le_M] at hu ⊢
      exact (Set.mem_singleton_iff.mp hu).symm
end TDudley
