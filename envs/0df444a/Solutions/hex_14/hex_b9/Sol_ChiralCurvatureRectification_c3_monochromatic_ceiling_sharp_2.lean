-- Prove2me | solution 2 for ChiralCurvatureRectification.c3_monochromatic_ceiling_sharp
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:37:19.210825+00:00
-- url     : https://prove2.me/submissions/a017829d-08b6-4b28-a21d-323a9a8ff3c7

import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ
import Theorems.hex_f0.hex_7d.Thm_ChiralCurvatureRectification_poly_hfac

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem solution (p q : Int) (hq : q > 0) (hp1 : q ≤ p) (hp2 : p ≤ 2 * q)
    (hc4 : 27 * (p * (p - q)) ^ 2 * q ^ 2 ≤ 2 * (p * (p - q) + q * q) ^ 3) (w : Int) :
    ((2 * p - q) ^ 2 ≤ 3 * q ^ 2) ∧
    (w ^ 3 - 6 * w - 4 = (w + 2) * (w ^ 2 - 2 * w - 2)) := by
  refine ⟨?_, by grind⟩
  let N := p * (p - q)
  let D := q * q
  have hN0 : N ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  have hD0 : D > 0 := Int.mul_pos hq hq
  have hNle2D : N ≤ 2 * D := by
    have h1 : p - q ≤ q := by omega
    have hm : p * (p - q) ≤ (2 * q) * q := Int.mul_le_mul hp2 h1 (by omega) (by omega)
    dsimp only [N, D]; grind
  -- Homogenized factorization:
  -- 2 (N + D)^3 - 27 N^2 D = (D - 2 N) * (-N^2 + 10 N D + 2 D^2)
  have hfac := poly_hfac N D
  have hquad_pos : -N * N + 10 * N * D + 2 * D * D > 0 := by
    have h10 : 10 * D - N ≥ 0 := by omega
    have hmul : N * (10 * D - N) ≥ 0 := Int.mul_nonneg hN0 h10
    have hD2 : D * D > 0 := Int.mul_pos hD0 hD0
    have heq : -N * N + 10 * N * D + 2 * D * D = N * (10 * D - N) + 2 * (D * D) := by
      clear hfac hc4 hNle2D h10 hmul hD2 hN0 hD0 hp1 hp2 hq
      grind
    omega
  have hprod_ge : (D - 2 * N) * (-N * N + 10 * N * D + 2 * D * D) ≥ 0 := by
    have hc4' : 2 * (N + D) ^ 3 - 27 * N ^ 2 * D ≥ 0 := by
      clear hfac hquad_pos hNle2D hN0 hD0 hp1 hp2 hq
      dsimp only [N, D] at *; grind
    omega
  have hDge2N : D - 2 * N ≥ 0 := by
    rcases Decidable.em (D - 2 * N ≥ 0) with hge | hlt
    · exact hge
    · have hpos : 2 * N - D > 0 := by omega
      have hp := Int.mul_pos hpos hquad_pos
      have : (D - 2 * N) * (-N * N + 10 * N * D + 2 * D * D) =
          -((2 * N - D) * (-N * N + 10 * N * D + 2 * D * D)) := by
        clear hfac hprod_ge hquad_pos hp hpos hlt hNle2D hN0 hD0 hp1 hp2 hq hc4
        grind
      omega
  have hid : (2 * p - q) ^ 2 - 3 * q ^ 2 = 2 * (2 * N - D) := by
    dsimp only [N, D]; grind
  omega
