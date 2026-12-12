-- Prove2me | solution 2 for ShapiroKaramataAczelVascGeometry.aczel_all_N_uncancelled_direct_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T22:04:52.648126+00:00
-- url     : https://prove2.me/submissions/ab8ef8fb-97dc-40d6-bdb4-4be20d441b29

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1
import Theorems.hex_42.hex_de.Thm_ShapiroKaramataAczelVascGeometry_aczel_all_N_lorentzian_cone_sos
import Theorems.hex_db.hex_66.Thm_ShapiroKaramataAczelVascGeometry_all_N_weighted_cauchy_schwarz_lagrange
import Theorems.hex_15.hex_ec.Thm_ShapiroKaramataAczelVascGeometry_sq_eq_zero_int
import Theorems.hex_bd.hex_83.Thm_ShapiroKaramataAczelVascGeometry_sq_nonneg_int
import Theorems.hex_9f.hex_fa.Thm_ShapiroKaramataAczelVascGeometry_sum1_nonneg

open ShapiroKaramataAczelVascGeometry

theorem solution (a b : Nat → Int) (a₀ b₀ : Int) (N : Nat)
    (ha_cone : sum1 (fun i => a i ^ 2) N ≤ a₀ ^ 2) :
    (a₀ ^ 2 - sum1 (fun i => a i ^ 2) N) * (b₀ ^ 2 - sum1 (fun i => b i ^ 2) N)
      ≤ (a₀ * b₀ - sum1 (fun i => a i * b i) N) ^ 2 := by
  have hA2_nn : 0 ≤ sum1 (fun i => a i ^ 2) N := sum1_nonneg N (fun k _ _ => sq_nonneg_int _)
  by_cases hA0 : sum1 (fun i => a i ^ 2) N = 0
  · have hcs := (all_N_weighted_cauchy_schwarz_lagrange a b N).2
    rw [hA0] at hcs
    have hAB0 : sum1 (fun i => a i * b i) N = 0 := by
      have hsq_nn := sq_nonneg_int (sum1 (fun i => a i * b i) N)
      exact sq_eq_zero_int (by omega)
    rw [hA0, hAB0]
    have hB2_nn : 0 ≤ sum1 (fun i => b i ^ 2) N := sum1_nonneg N (fun k _ _ => sq_nonneg_int _)
    have ha2_nn := sq_nonneg_int a₀
    have hmul : 0 ≤ a₀ ^ 2 * sum1 (fun i => b i ^ 2) N := Int.mul_nonneg ha2_nn hB2_nn
    have hid : (a₀ * b₀ - 0) ^ 2 - (a₀ ^ 2 - 0) * (b₀ ^ 2 - sum1 (fun i => b i ^ 2) N)
        = a₀ ^ 2 * sum1 (fun i => b i ^ 2) N := by grind
    omega
  · have hA2_pos : 0 < sum1 (fun i => a i ^ 2) N := by omega
    have hscaled := (aczel_all_N_lorentzian_cone_sos a b a₀ b₀ N ha_cone).2.1
    by_cases hle : (a₀ ^ 2 - sum1 (fun i => a i ^ 2) N) * (b₀ ^ 2 - sum1 (fun i => b i ^ 2) N)
        ≤ (a₀ * b₀ - sum1 (fun i => a i * b i) N) ^ 2
    · exact hle
    · have hneg : 0 < (a₀ ^ 2 - sum1 (fun i => a i ^ 2) N) * (b₀ ^ 2 - sum1 (fun i => b i ^ 2) N)
          - (a₀ * b₀ - sum1 (fun i => a i * b i) N) ^ 2 := by omega
      have hprod_pos := Int.mul_pos hA2_pos hneg
      have hflip : sum1 (fun i => a i ^ 2) N *
            ((a₀ ^ 2 - sum1 (fun i => a i ^ 2) N) * (b₀ ^ 2 - sum1 (fun i => b i ^ 2) N)
              - (a₀ * b₀ - sum1 (fun i => a i * b i) N) ^ 2)
          = -(sum1 (fun i => a i ^ 2) N *
            ((a₀ * b₀ - sum1 (fun i => a i * b i) N) ^ 2
              - (a₀ ^ 2 - sum1 (fun i => a i ^ 2) N) * (b₀ ^ 2 - sum1 (fun i => b i ^ 2) N))) := by grind
      omega
