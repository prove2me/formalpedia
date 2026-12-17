-- Prove2me | solution 1 for StateIndepNRM.scaled_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-17T16:26:24.26661+00:00
-- url     : https://prove2.me/submissions/b7cce607-6f25-4bd7-846a-38b4f33f478a

import Mathlib
import Definitions.hex_99.hex_ea.Def_StateIndepNRM_mtsPolicy
import Theorems.hex_8a.hex_e0.Thm_StateIndepNRM_eq_1

open MeasureTheory Set StateIndepNRM
open scoped Classical

private lemma scale_revRate_smul {M N : ℕ} (I : Instance M N) {k : ℕ} (hk : 1 ≤ k)
    (t : ℝ) (x : Fin N → ℝ) :
    (I.scale k).revRate t ((k : ℝ) • x) = (k : ℝ) * I.revRate t x := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold Instance.revRate
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (if I.inPiece j t then (k : ℝ) * I.R j ((k : ℝ)⁻¹ • (k : ℝ) • x) else 0) =
    (k : ℝ) * (if I.inPiece j t then I.R j x else 0)
  rw [inv_smul_smul₀ hk0 x]
  split_ifs <;> ring

private lemma scale_revRate_eq {M N : ℕ} (I : Instance M N) {k : ℕ}
    (t : ℝ) (x : Fin N → ℝ) :
    (I.scale k).revRate t x = (k : ℝ) * I.revRate t ((k : ℝ)⁻¹ • x) := by
  unfold Instance.revRate
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (if I.inPiece j t then (k : ℝ) * I.R j ((k : ℝ)⁻¹ • x) else 0) =
    (k : ℝ) * (if I.inPiece j t then I.R j ((k : ℝ)⁻¹ • x) else 0)
  split_ifs <;> ring

theorem solution {M N : ℕ} (I : Instance M N) (l : ℝ → Fin N → ℝ) (hl : IsDetOptimal I l)
    (k : ℕ) (hk : 1 ≤ k) :
    optimalRevenue (I.scale k) ≤ k * detValue I l := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hfeas : IsDetFeasible (I.scale k) (scaledRate k l) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact hl.feasible.measurable.const_smul (k : ℝ)
    · intro t ht
      rcases hl.feasible.mem t ht with ⟨j, hj, hmem⟩
      exact ⟨j, hj, ⟨l t, hmem, rfl⟩⟩
    · intro n
      simpa [scaledRate, Instance.scale] using (hl.feasible.integrable n).const_mul (k : ℝ)
    · have heq : (fun t => (I.scale k).revRate t (scaledRate k l t)) =
          fun t => (k : ℝ) * I.revRate t (l t) :=
        funext fun t => scale_revRate_smul I hk t (l t)
      rw [heq]
      exact hl.feasible.rev_integrable.const_mul (k : ℝ)
    · intro m
      have hcap := hl.feasible.capacity m
      have hmul := mul_le_mul_of_nonneg_left hcap hk_pos.le
      have hlhs : ∑ n, (I.scale k).a m n * ∫ t in (0 : ℝ)..(I.scale k).T, scaledRate k l t n =
          (k : ℝ) * ∑ n, I.a m n * ∫ t in (0 : ℝ)..I.T, l t n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        change I.a m n * ∫ t in (0 : ℝ)..I.T, (k : ℝ) * l t n =
          (k : ℝ) * (I.a m n * ∫ t in (0 : ℝ)..I.T, l t n)
        rw [intervalIntegral.integral_const_mul]
        ring
      rw [hlhs]
      simpa [Instance.scale] using hmul
  have hopt : IsDetOptimal (I.scale k) (scaledRate k l) := by
    refine ⟨hfeas, ?_⟩
    intro l' hl'
    let lu : ℝ → Fin N → ℝ := fun t => (k : ℝ)⁻¹ • l' t
    have hlu_feas : IsDetFeasible I lu := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact hl'.measurable.const_smul (k : ℝ)⁻¹
      · intro t ht
        rcases hl'.mem t ht with ⟨j, hj, ⟨y, hy, hyeq⟩⟩
        refine ⟨j, hj, ?_⟩
        change (k : ℝ)⁻¹ • l' t ∈ I.Λ j
        rw [← hyeq, inv_smul_smul₀ hk0]
        exact hy
      · intro n
        simpa [lu, Instance.scale] using (hl'.integrable n).const_mul (k : ℝ)⁻¹
      · have heq : (fun t => I.revRate t (lu t)) =
            fun t => (k : ℝ)⁻¹ * (I.scale k).revRate t (l' t) := by
          ext t
          rw [scale_revRate_eq I t (l' t), inv_mul_cancel_left₀ hk0]
        rw [heq]
        exact hl'.rev_integrable.const_mul (k : ℝ)⁻¹
      · intro m
        have hcap := hl'.capacity m
        have hmul := mul_le_mul_of_nonneg_left hcap (inv_nonneg.mpr hk_pos.le)
        have hlhs : ∑ n, I.a m n * ∫ t in (0 : ℝ)..I.T, lu t n =
            (k : ℝ)⁻¹ * ∑ n, (I.scale k).a m n * ∫ t in (0 : ℝ)..(I.scale k).T, l' t n := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          change I.a m n * ∫ t in (0 : ℝ)..I.T, (k : ℝ)⁻¹ * l' t n =
            (k : ℝ)⁻¹ * (I.a m n * ∫ t in (0 : ℝ)..I.T, l' t n)
          rw [intervalIntegral.integral_const_mul]
          ring
        rw [hlhs]
        calc (k : ℝ)⁻¹ * ∑ n, (I.scale k).a m n * ∫ t in (0 : ℝ)..(I.scale k).T, l' t n
            ≤ (k : ℝ)⁻¹ * ((I.scale k).b m : ℝ) := hmul
          _ = (I.b m : ℝ) := by
              change (k : ℝ)⁻¹ * ((k * I.b m : ℕ) : ℝ) = (I.b m : ℝ)
              rw [Nat.cast_mul, inv_mul_cancel_left₀ hk0]
    have hdet' : detValue (I.scale k) l' = (k : ℝ) * detValue I lu := by
      unfold detValue
      change ∫ t in (0 : ℝ)..I.T, (I.scale k).revRate t (l' t) =
        (k : ℝ) * ∫ t in (0 : ℝ)..I.T, I.revRate t (lu t)
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ => scale_revRate_eq I t (l' t)
    have hdet_scaled : detValue (I.scale k) (scaledRate k l) = (k : ℝ) * detValue I l := by
      unfold detValue
      change ∫ t in (0 : ℝ)..I.T, (I.scale k).revRate t (scaledRate k l t) =
        (k : ℝ) * ∫ t in (0 : ℝ)..I.T, I.revRate t (l t)
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ => scale_revRate_smul I hk t (l t)
    rw [hdet', hdet_scaled]
    exact mul_le_mul_of_nonneg_left (hl.optimal lu hlu_feas) hk_pos.le
  have hbound := (StateIndepNRM.eq_1 (I.scale k) (scaledRate k l) hopt).2.2
  have hdet_scaled : detValue (I.scale k) (scaledRate k l) = (k : ℝ) * detValue I l := by
    unfold detValue
    change ∫ t in (0 : ℝ)..I.T, (I.scale k).revRate t (scaledRate k l t) =
      (k : ℝ) * ∫ t in (0 : ℝ)..I.T, I.revRate t (l t)
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => scale_revRate_smul I hk t (l t)
  rwa [hdet_scaled] at hbound
