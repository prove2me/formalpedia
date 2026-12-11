-- Prove2me | solution 1 for TaoFinitaryISP.lemma3_i
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T04:22:19.466951+00:00
-- url     : https://prove2.me/submissions/9977a63f-6d16-469f-8a7c-8e725aab7215

import Definitions.hex_ea.hex_f7.Def_TaoFinitaryISP_Defs
import Mathlib

open TaoFinitaryISP
open scoped InnerProductSpace ENNReal NNReal

namespace TaoAux_lemma3_i

theorem sq_sum_ne_top (v : L2) : ∑' i, ((‖v i‖₊ : ℝ≥0∞) ^ 2) ≠ ∞ := by
  have h1 : Summable (fun i => ‖v i‖ ^ (2 : ℝ≥0∞).toReal) :=
    (lp.hasSum_norm (by norm_num) v).summable
  have h2 : Summable (fun i => ((‖v i‖₊ ^ 2 : ℝ≥0) : ℝ)) := by
    refine h1.congr fun i => ?_
    simp
  have h3 : Summable (fun i => (‖v i‖₊ ^ 2 : ℝ≥0)) := NNReal.summable_coe.mp h2
  have h4 := ENNReal.tsum_coe_ne_top_iff_summable.mpr h3
  simpa [ENNReal.coe_pow] using h4

theorem tailSq_shift (x : ℕ → ℂ) (M : ℕ) :
    tailSq x M = ∑' k, ((‖x (k + (M - 1))‖₊ : ℝ≥0∞) ^ 2) := by
  unfold tailSq
  have hinj : Function.Injective (fun k : ℕ => k + (M - 1)) := add_left_injective _
  have hsupp : Function.support (fun i => if M ≤ i + 1 then ((‖x i‖₊ : ℝ≥0∞) ^ 2) else 0) ⊆
      Set.range (fun k : ℕ => k + (M - 1)) := by
    intro i hi
    rw [Function.mem_support] at hi
    have hMi : M ≤ i + 1 := by
      by_contra h
      exact hi (if_neg h)
    exact ⟨i - (M - 1), by simp only; omega⟩
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun k => ?_
  rw [if_pos (by omega)]

theorem tail_small (v : L2) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ M0 : ℕ, ∀ M ≥ M0, tailSq (fun i => v i) M ≤ ε := by
  have ht := ENNReal.tendsto_sum_nat_add (fun i => ((‖v i‖₊ : ℝ≥0∞) ^ 2)) (sq_sum_ne_top v)
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp ((tendsto_order.1 ht).2 ε hε)
  refine ⟨a + 1, fun M hM => ?_⟩
  have hM1 : a ≤ M - 1 := by omega
  rw [tailSq_shift]
  exact (ha (M - 1) hM1).le

theorem tail_small_fin {m : ℕ} (vs : Fin m → L2) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ M0 : ℕ, ∀ i : Fin m, ∀ M ≥ M0, tailSq (fun j => vs i j) M ≤ ε := by
  choose G hG using fun i : Fin m => tail_small (vs i) hε
  exact ⟨Finset.univ.sup G, fun i M hM =>
    hG i M (le_trans (Finset.le_sup (Finset.mem_univ i)) hM)⟩

theorem norm_coeff_col (T : L2 →L[ℂ] L2) (i j : ℕ) :
    ‖coeff T i j‖₊ = ‖(T (lp.single 2 j (1 : ℂ))) i‖₊ := by
  unfold coeff
  rw [lp.inner_single_left]
  simp

theorem norm_coeff_row (T : L2 →L[ℂ] L2) (i j : ℕ) :
    ‖coeff T i j‖₊ = ‖(ContinuousLinearMap.adjoint T (lp.single 2 i (1 : ℂ))) j‖₊ := by
  unfold coeff
  rw [← ContinuousLinearMap.adjoint_inner_left, lp.inner_single_right]
  simp


end TaoAux_lemma3_i

open TaoAux_lemma3_i

theorem solution (T : L2 →L[ℂ] L2) (hT : ‖T‖ ≤ 1) :
    ∃ F : ℕ → ℕ, IsGrowthFunction F ∧ IsFTight F (coeff T) := by
  have hG : ∀ n : ℕ, ∃ M0 : ℕ,
      (∀ i : Fin n, ∀ M ≥ M0, tailSq (fun j =>
        (ContinuousLinearMap.adjoint T (lp.single 2 (i : ℕ) (1 : ℂ))) j) M ≤ ((n : ℝ≥0∞))⁻¹) ∧
      (∀ i : Fin n, ∀ M ≥ M0, tailSq (fun j =>
        (T (lp.single 2 (i : ℕ) (1 : ℂ))) j) M ≤ ((n : ℝ≥0∞))⁻¹) := by
    intro n
    obtain ⟨A, hA⟩ := tail_small_fin
      (fun i : Fin n => ContinuousLinearMap.adjoint T (lp.single 2 (i : ℕ) (1 : ℂ)))
      (ε := (n : ℝ≥0∞)⁻¹) (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _))
    obtain ⟨B, hB⟩ := tail_small_fin
      (fun i : Fin n => T (lp.single 2 (i : ℕ) (1 : ℂ)))
      (ε := (n : ℝ≥0∞)⁻¹) (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _))
    exact ⟨max A B, fun i M hM => hA i M (le_trans (le_max_left _ _) hM),
      fun i M hM => hB i M (le_trans (le_max_right _ _) hM)⟩
  choose G hG1 hG2 using hG
  let F : ℕ → ℕ := fun k => Nat.rec (G 0) (fun n prev => max (G (n + 1)) (prev + 1)) k
  have hFs : ∀ k, F (k + 1) = max (G (k + 1)) (F k + 1) := fun k => rfl
  have hFG : ∀ k, G k ≤ F k := by
    intro k
    cases k with
    | zero => exact le_refl _
    | succ n =>
      rw [hFs]
      exact le_max_left _ _
  refine ⟨F, strictMono_nat_of_lt_succ fun k => ?_, fun N hN => ⟨fun i hi => ?_, fun j hj => ?_⟩⟩
  · rw [hFs]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  · have h := hG1 N ⟨i, hi⟩ (F N) (hFG N)
    unfold tailSq at h
    simpa only [norm_coeff_row] using h
  · have h := hG2 N ⟨j, hj⟩ (F N) (hFG N)
    unfold tailSq at h
    simpa only [norm_coeff_col] using h
