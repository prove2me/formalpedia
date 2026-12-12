-- Prove2me | solution 2 for ShapiroKaramataAczelVascGeometry.aczel_all_N_lorentzian_cone_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T22:04:35.885139+00:00
-- url     : https://prove2.me/submissions/d9e08327-d662-48f8-a34e-c9987c2d9ed6

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1
import Theorems.hex_db.hex_66.Thm_ShapiroKaramataAczelVascGeometry_all_N_weighted_cauchy_schwarz_lagrange
import Theorems.hex_bd.hex_83.Thm_ShapiroKaramataAczelVascGeometry_sq_nonneg_int
import Theorems.hex_9f.hex_fa.Thm_ShapiroKaramataAczelVascGeometry_sum1_nonneg
import Theorems.hex_ee.hex_63.Thm_ShapiroKaramataAczelVascGeometry_sumPairs_nonneg

open ShapiroKaramataAczelVascGeometry

theorem solution (a b : Nat → Int) (a₀ b₀ : Int) (N : Nat)
    (ha_cone : sum1 (fun i => a i ^ 2) N ≤ a₀ ^ 2) :
    let A₂ := sum1 (fun i => a i ^ 2) N;
    let B₂ := sum1 (fun i => b i ^ 2) N;
    let AB := sum1 (fun i => a i * b i) N;
    A₂ * ((a₀ * b₀ - AB) ^ 2 - (a₀ ^ 2 - A₂) * (b₀ ^ 2 - B₂))
      = (b₀ * A₂ - a₀ * AB) ^ 2 + (a₀ ^ 2 - A₂) * sumPairs (fun i j => (a i * b j - a j * b i) ^ 2) N ∧
    0 ≤ A₂ * ((a₀ * b₀ - AB) ^ 2 - (a₀ ^ 2 - A₂) * (b₀ ^ 2 - B₂)) ∧
    (0 ≤ a₀ → 0 ≤ b₀ → B₂ ≤ b₀ ^ 2 → AB ≤ a₀ * b₀) := by
  dsimp only
  have hlag := (all_N_weighted_cauchy_schwarz_lagrange a b N).1
  have hid : sum1 (fun i => a i ^ 2) N *
        ((a₀ * b₀ - sum1 (fun i => a i * b i) N) ^ 2
          - (a₀ ^ 2 - sum1 (fun i => a i ^ 2) N) * (b₀ ^ 2 - sum1 (fun i => b i ^ 2) N))
      = (b₀ * sum1 (fun i => a i ^ 2) N - a₀ * sum1 (fun i => a i * b i) N) ^ 2
        + (a₀ ^ 2 - sum1 (fun i => a i ^ 2) N) * sumPairs (fun i j => (a i * b j - a j * b i) ^ 2) N := by
    rw [← hlag]; grind
  have ht1 := sq_nonneg_int (b₀ * sum1 (fun i => a i ^ 2) N - a₀ * sum1 (fun i => a i * b i) N)
  have hsp : 0 ≤ sumPairs (fun i j => (a i * b j - a j * b i) ^ 2) N :=
    sumPairs_nonneg N (fun i j _ _ _ => sq_nonneg_int (a i * b j - a j * b i))
  have ht2 := Int.mul_nonneg (by omega : 0 ≤ a₀ ^ 2 - sum1 (fun i => a i ^ 2) N) hsp
  refine ⟨hid, by omega, ?_⟩
  intro ha0 hb0 hb_cone
  have hcs := (all_N_weighted_cauchy_schwarz_lagrange a b N).2
  have hA2_nn : 0 ≤ sum1 (fun i => a i ^ 2) N := sum1_nonneg N (fun k _ _ => sq_nonneg_int _)
  have hB2_nn : 0 ≤ sum1 (fun i => b i ^ 2) N := sum1_nonneg N (fun k _ _ => sq_nonneg_int _)
  have hprod : sum1 (fun i => a i ^ 2) N * sum1 (fun i => b i ^ 2) N ≤ a₀ ^ 2 * b₀ ^ 2 := by
    have h1 := Int.mul_le_mul_of_nonneg_right ha_cone hB2_nn
    have h2 := Int.mul_le_mul_of_nonneg_left hb_cone (sq_nonneg_int a₀)
    omega
  have hsq_le : (sum1 (fun i => a i * b i) N) ^ 2 ≤ (a₀ * b₀) ^ 2 := by
    have hrew : (a₀ * b₀) ^ 2 = a₀ ^ 2 * b₀ ^ 2 := by grind
    omega
  by_cases hgt : sum1 (fun i => a i * b i) N ≤ a₀ * b₀
  · exact hgt
  · have hpos_ab : 0 ≤ a₀ * b₀ := Int.mul_nonneg ha0 hb0
    have hdiff_pos : 0 < sum1 (fun i => a i * b i) N - a₀ * b₀ := by omega
    have hsum_pos : 0 < sum1 (fun i => a i * b i) N + a₀ * b₀ := by omega
    have hfac : (sum1 (fun i => a i * b i) N) ^ 2 - (a₀ * b₀) ^ 2
        = (sum1 (fun i => a i * b i) N - a₀ * b₀) * (sum1 (fun i => a i * b i) N + a₀ * b₀) := by grind
    have hgt_sq : 0 < (sum1 (fun i => a i * b i) N - a₀ * b₀) * (sum1 (fun i => a i * b i) N + a₀ * b₀) :=
      Int.mul_pos hdiff_pos hsum_pos
    omega
