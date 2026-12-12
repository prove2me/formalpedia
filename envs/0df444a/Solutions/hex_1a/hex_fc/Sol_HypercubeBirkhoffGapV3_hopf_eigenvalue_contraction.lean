-- Prove2me | solution 1 for HypercubeBirkhoffGapV3.hopf_eigenvalue_contraction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:32:04.700821+00:00
-- url     : https://prove2.me/submissions/68857114-af8d-455d-b806-258a9b065aee

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ
import Theorems.hex_3c.hex_57.Thm_HypercubeBirkhoffGapV3_hopf_row_tv_contraction
import Theorems.hex_0c.hex_8d.Thm_HypercubeBirkhoffGapV3_sumFin_le_sumFin
import Theorems.hex_d1.hex_f5.Thm_HypercubeBirkhoffGapV3_sumFin_scale
import Theorems.hex_47.hex_3a.Thm_HypercubeBirkhoffGapV3_sumFin_sub

open HypercubeBirkhoffGapV3

theorem solution
    (P : Nat → Nat → Int) (z : Nat → Int) (N r0 s0 : Nat) (R lam2 kn kd : Int)
    (hR : 0 < R) (hkd : 0 < kd) (hk : kd ≤ kn)
    (hpos : ∀ i j, j < N → 0 ≤ P i j)
    (hsum : ∀ i, sumFin (fun j => P i j) N = R)
    (hcr : ∀ r s j k, j < N → k < N → kd * kd * P r j * P s k ≤ kn * kn * P r k * P s j)
    (hz_min : ∀ j, j < N → z s0 ≤ z j)
    (hz_max : ∀ j, j < N → z j ≤ z r0)
    (hosc : z s0 < z r0)
    (heig_r : sumFin (fun j => P r0 j * z j) N = lam2 * z r0)
    (heig_s : sumFin (fun j => P s0 j * z j) N = lam2 * z s0) :
    ((kn + kd) * lam2 ≤ (kn - kd) * R ∧ (kn + kd) * (-lam2) ≤ (kn - kd) * R) ∧
    ((∃ j0 k0, j0 < N ∧ k0 < N ∧ P s0 j0 ≤ P r0 j0 ∧ P r0 k0 < P s0 k0 ∧
        kd * kd * P r0 j0 * P s0 k0 < kn * kn * P r0 k0 * P s0 j0) →
      (kn + kd) * lam2 < (kn - kd) * R) ∧
    ((∃ j0 k0, j0 < N ∧ k0 < N ∧ P r0 j0 ≤ P s0 j0 ∧ P s0 k0 < P r0 k0 ∧
        kd * kd * P s0 j0 * P r0 k0 < kn * kn * P s0 k0 * P r0 j0) →
      (kn + kd) * (-lam2) < (kn - kd) * R) := by
  have hosc_bound : ∀ (a b : Nat),
      sumFin (fun j => P a j * z j) N - sumFin (fun j => P b j * z j) N ≤
      (posPartSum P N a b - posPartSumOther P N a b) * (z r0 - z s0) := by
    intro a b
    -- Split (P a j - P b j) * z j by sign of (P a j - P b j)
    have hlhs : sumFin (fun j => P a j * z j) N - sumFin (fun j => P b j * z j) N =
        sumFin (fun j => (P a j - P b j) * z j) N := by
      rw [← sumFin_sub]
      have hfun : (fun j => P a j * z j - P b j * z j) = (fun j => (P a j - P b j) * z j) :=
        funext (fun j => by grind)
      rw [hfun]
    have hupper : sumFin (fun j => (P a j - P b j) * z j) N ≤
        sumFin (fun j => if P b j ≤ P a j then (P a j - P b j) * z r0 else (P a j - P b j) * z s0) N := by
      apply sumFin_le_sumFin
      intro j hj
      by_cases h : P b j ≤ P a j
      · simp only [h, ↓reduceIte]
        exact Int.mul_le_mul_of_nonneg_left (hz_max j hj) (by omega)
      · simp only [h, ↓reduceIte]
        have h1 : 0 ≤ P b j - P a j := by omega
        have h2 : z s0 ≤ z j := hz_min j hj
        have hmul := Int.mul_le_mul_of_nonneg_left h2 h1
        have e1 : (P b j - P a j) * z s0 = -((P a j - P b j) * z s0) := by grind
        have e2 : (P b j - P a j) * z j = -((P a j - P b j) * z j) := by grind
        omega
    -- Rewrite the upper sum as (posPartSum - posPartSumOther) * (z r0 - z s0) using ∑(P a j - P b j) = 0
    have hzero : sumFin (fun j => P a j - P b j) N = 0 := by
      rw [sumFin_sub, hsum a, hsum b]; omega
    have hsplit_eq : sumFin (fun j => if P b j ≤ P a j then (P a j - P b j) * z r0 else (P a j - P b j) * z s0) N =
        (posPartSum P N a b - posPartSumOther P N a b) * (z r0 - z s0) := by
      have hsub : sumFin (fun j => if P b j ≤ P a j then (P a j - P b j) * z r0 else (P a j - P b j) * z s0) N -
          z s0 * sumFin (fun j => P a j - P b j) N =
          sumFin (fun j => (z r0 - z s0) * (if P b j ≤ P a j then P a j - P b j else 0)) N := by
        rw [← sumFin_scale, ← sumFin_sub]
        have hfun : (fun j => (if P b j ≤ P a j then (P a j - P b j) * z r0 else (P a j - P b j) * z s0) -
              z s0 * (P a j - P b j)) =
            (fun j => (z r0 - z s0) * (if P b j ≤ P a j then P a j - P b j else 0)) := by
          funext j; by_cases h : P b j ≤ P a j <;> simp [h] <;> grind
        rw [hfun]
      rw [hzero, Int.mul_zero, Int.sub_zero, sumFin_scale] at hsub
      have htv : sumFin (fun j => if P b j ≤ P a j then P a j - P b j else 0) N =
          posPartSum P N a b - posPartSumOther P N a b := by
        unfold posPartSum posPartSumOther
        rw [← sumFin_sub]
        have hfun : (fun j => (if P b j ≤ P a j then P a j else 0) - (if P b j ≤ P a j then P b j else 0)) =
            (fun j => if P b j ≤ P a j then P a j - P b j else 0) := by
          funext j; by_cases h : P b j ≤ P a j <;> simp [h]
        rw [hfun]
      rw [htv] at hsub; grind
    omega
  -- Apply oscillation bound for (r0, s0) -> lam2 <= TV(r0, s0) and (s0, r0) -> -lam2 <= TV(s0, r0)
  have h1 := hosc_bound r0 s0
  rw [heig_r, heig_s] at h1
  have hlam2_le : lam2 ≤ posPartSum P N r0 s0 - posPartSumOther P N r0 s0 := by
    have hfac : lam2 * z r0 - lam2 * z s0 = lam2 * (z r0 - z s0) := by grind
    have hdiff : 0 ≤ (posPartSum P N r0 s0 - posPartSumOther P N r0 s0 - lam2) * (z r0 - z s0) := by grind
    by_cases h : lam2 ≤ posPartSum P N r0 s0 - posPartSumOther P N r0 s0
    · exact h
    · have hpos1 : 0 < lam2 - (posPartSum P N r0 s0 - posPartSumOther P N r0 s0) := by omega
      have hmul := Int.mul_pos hpos1 (by omega : 0 < z r0 - z s0)
      have heq : (lam2 - (posPartSum P N r0 s0 - posPartSumOther P N r0 s0)) * (z r0 - z s0) =
          -((posPartSum P N r0 s0 - posPartSumOther P N r0 s0 - lam2) * (z r0 - z s0)) := by grind
      omega
  have h2 := hosc_bound s0 r0
  rw [heig_r, heig_s] at h2
  have hmlam2_le : -lam2 ≤ posPartSum P N s0 r0 - posPartSumOther P N s0 r0 := by
    have hdiff : 0 ≤ (posPartSum P N s0 r0 - posPartSumOther P N s0 r0 - (-lam2)) * (z r0 - z s0) := by grind
    by_cases h : -lam2 ≤ posPartSum P N s0 r0 - posPartSumOther P N s0 r0
    · exact h
    · have hpos1 : 0 < (-lam2) - (posPartSum P N s0 r0 - posPartSumOther P N s0 r0) := by omega
      have hmul := Int.mul_pos hpos1 (by omega : 0 < z r0 - z s0)
      have heq : ((-lam2) - (posPartSum P N s0 r0 - posPartSumOther P N s0 r0)) * (z r0 - z s0) =
          -((posPartSum P N s0 r0 - posPartSumOther P N s0 r0 - (-lam2)) * (z r0 - z s0)) := by grind
      omega
  have ⟨htv1_le, htv1_lt⟩ := hopf_row_tv_contraction P N r0 s0 R kn kd hR hkd hk hpos (hsum r0) (hsum s0) (hcr r0 s0)
  have ⟨htv2_le, htv2_lt⟩ := hopf_row_tv_contraction P N s0 r0 R kn kd hR hkd hk hpos (hsum s0) (hsum r0) (hcr s0 r0)
  have hknkd_pos : 0 < kn + kd := by omega
  have hm1 := Int.mul_le_mul_of_nonneg_left hlam2_le (by omega : 0 ≤ kn + kd)
  have hm2 := Int.mul_le_mul_of_nonneg_left hmlam2_le (by omega : 0 ≤ kn + kd)
  refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
  · intro hex; have := htv1_lt hex; omega
  · intro hex; have := htv2_lt hex; omega
