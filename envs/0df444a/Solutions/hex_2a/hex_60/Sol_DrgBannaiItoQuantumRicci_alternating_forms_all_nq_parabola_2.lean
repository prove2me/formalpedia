-- Prove2me | solution 2 for DrgBannaiItoQuantumRicci.alternating_forms_all_nq_parabola
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:27:41.480819+00:00
-- url     : https://prove2.me/submissions/ae62bbef-3698-490a-bbe3-2ceb6f94af13

import Theorems.hex_67.hex_00.Thm_DrgBannaiItoQuantumRicci_alt_poly_id
import Theorems.hex_42.hex_8b.Thm_DrgBannaiItoQuantumRicci_alt_step1_id
import Theorems.hex_b2.hex_5d.Thm_DrgBannaiItoQuantumRicci_alt_step2_id
import Theorems.hex_2d.hex_1e.Thm_DrgBannaiItoQuantumRicci_mul_ge_mul_of_ge
import Theorems.hex_0d.hex_23.Thm_DrgBannaiItoQuantumRicci_sq_nonneg_int

open DrgBannaiItoQuantumRicci

theorem solution (q X : Int) (hq : q ≥ 2) (hX : X ≥ q * q) :
    let k_num := (q * q * X - 1) * (q * X - 1)
    let a1 := q * X * (q + 1) - q * q - 2
    let c2 := q * q * (q * q + 1)
    (2 * c2 - 4) * k_num > a1 * a1 * (q * q - 1) := by
  dsimp only
  have hq2 : q * q ≥ 4 := mul_ge_mul_of_ge hq hq (by omega) (by omega)
  have hq3 : q * q * q ≥ 8 := mul_ge_mul_of_ge hq2 hq (by omega) (by omega)
  have hq5 : q * q * q * q * q ≥ 0 :=
    Int.mul_nonneg (Int.mul_nonneg (by omega : q * q * q ≥ 0) (by omega : q ≥ 0)) (by omega : q ≥ 0)
  have ha1_pos : q * X * (q + 1) - q * q - 2 ≥ 0 := by
    have h3 : q * (q * q) ≥ 2 * (q * q) := mul_ge_mul_of_ge hq (by omega : q * q ≥ q * q) (by omega) (by omega)
    have hqX : q * X ≥ q * (q * q) := mul_ge_mul_of_ge (by omega : q ≥ q) hX (by omega) (by omega)
    have h2 : q * X * (q + 1) ≥ q * (q * q) * (q + 1) :=
      mul_ge_mul_of_ge hqX (by omega : q + 1 ≥ q + 1) (by omega) (by omega)
    have h4 : q * (q * q) * (q + 1) ≥ 2 * (q * q) * 3 := mul_ge_mul_of_ge h3 (by omega : q + 1 ≥ 3) (by omega) (by omega)
    omega
  have ha1_ub : q * X * (q + 1) - q * q - 2 < q * (q + 1) * X := by
    have heq : q * (q + 1) * X - (q * X * (q + 1) - q * q - 2) = q * q + 2 := by grind
    omega
  have hrhs_sq : (q * X * (q + 1) - q * q - 2) * (q * X * (q + 1) - q * q - 2)
                 ≤ (q * (q + 1) * X) * (q * (q + 1) * X) :=
    mul_ge_mul_of_ge (by omega) (by omega) ha1_pos ha1_pos
  have hrhs : (q * X * (q + 1) - q * q - 2) * (q * X * (q + 1) - q * q - 2) * (q * q - 1)
              ≤ (q * (q + 1) * X) * (q * (q + 1) * X) * (q * q - 1) :=
    mul_ge_mul_of_ge hrhs_sq (by omega : q * q - 1 ≥ q * q - 1) (sq_nonneg_int _) (by omega)
  have h3X : 3 * X - 2 * q * q - 2 * q ≥ 0 := by
    have hq2_2q : q * q ≥ 2 * q := mul_ge_mul_of_ge hq (by omega : q ≥ q) (by omega) (by omega)
    have heq : 3 * X - 2 * q * q - 2 * q = 3 * (X - q * q) + (q * q - 2 * q) := by grind
    omega
  have hk_lb : 2 * ((q * q * X - 1) * (q * X - 1)) > (2 * q * q * q - 3) * (X * X) := by
    have hXpos : X * (3 * X - 2 * q * q - 2 * q) ≥ 0 := Int.mul_nonneg (by omega) h3X
    have heq : 2 * ((q * q * X - 1) * (q * X - 1)) - (2 * q * q * q - 3) * (X * X)
               = X * (3 * X - 2 * q * q - 2 * q) + 2 := by grind
    omega
  have hpoly : (q * q * (q * q + 1) - 2) * (2 * q * q * q - 3)
               ≥ q * q * ((q + 1) * (q + 1)) * (q * q - 1) := by
    have hterm1 : (q * q * q * q * q) * ((q - 2) * (2 * q + 3)) ≥ 0 :=
      Int.mul_nonneg hq5 (Int.mul_nonneg (by omega) (by omega))
    have ht2a : 3 * (q * q) * (q - 1) ≥ 12 := mul_ge_mul_of_ge (by omega : 3 * (q * q) ≥ 12) (by omega : q - 1 ≥ 1) (by omega) (by omega)
    have ht2b : q * (3 * (q * q) - 2) ≥ 20 := mul_ge_mul_of_ge hq (by omega : 3 * (q * q) - 2 ≥ 10) (by omega) (by omega)
    have hterm2 : (q * q) * (3 * (q * q) * (q - 1) + q * (3 * (q * q) - 2) - 2) ≥ 0 :=
      Int.mul_nonneg (by omega) (by omega)
    have heq := alt_poly_id q
    omega
  have hc2m2 : q * q * (q * q + 1) - 2 ≥ 18 := by
    have : q * q * (q * q + 1) ≥ 4 * 5 := mul_ge_mul_of_ge hq2 (by omega) (by omega) (by omega)
    omega
  have hstep1 : (2 * (q * q * (q * q + 1)) - 4) * ((q * q * X - 1) * (q * X - 1))
                > (q * q * (q * q + 1) - 2) * ((2 * q * q * q - 3) * (X * X)) := by
    have hpos : (q * q * (q * q + 1) - 2) * (2 * ((q * q * X - 1) * (q * X - 1)) - (2 * q * q * q - 3) * (X * X)) > 0 :=
      Int.mul_pos (by omega) (by omega)
    have heq := alt_step1_id q X
    omega
  have hstep2 : (q * q * (q * q + 1) - 2) * ((2 * q * q * q - 3) * (X * X))
                ≥ (q * (q + 1) * X) * (q * (q + 1) * X) * (q * q - 1) := by
    have hmul : ((q * q * (q * q + 1) - 2) * (2 * q * q * q - 3)
                 - q * q * ((q + 1) * (q + 1)) * (q * q - 1)) * (X * X) ≥ 0 :=
      Int.mul_nonneg (by omega) (sq_nonneg_int X)
    have heq := alt_step2_id q X
    omega
  omega
