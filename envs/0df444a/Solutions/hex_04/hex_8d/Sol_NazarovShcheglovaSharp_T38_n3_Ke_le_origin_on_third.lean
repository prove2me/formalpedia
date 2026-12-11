-- Prove2me | solution 1 for NazarovShcheglovaSharp.T38_n3_Ke_le_origin_on_third
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:27:26.157025+00:00
-- url     : https://prove2.me/submissions/2a376676-e8dd-4d19-8674-20c7b66767fe

import Definitions.hex_9e.hex_2a.Def_NazarovShcheglovaSharp_9VGA5B
import Theorems.hex_e6.hex_8f.Thm_NazarovShcheglovaSharp_T36_n3_quadratic_pos
import Theorems.hex_fc.hex_5e.Thm_NazarovShcheglovaSharp_T37_n3_quartic_tail_bound

open NazarovShcheglovaSharp

theorem solution (x D : Int) (hx : 0 ≤ x) (hD : 0 < D) (h3x : 3 * x ≤ D) :
    0 ≤ (34 * (D * D) - 128 * (D * x) + 138 * (x * x)) * ((D * D) * (D * D)) +
        (2 * ((D * D) * (D * D)) - 60 * ((x * x) * (x * x))) * (D * D) +
        15 * (((x * x) * (x * x)) * (x * x)) := by
  have hq := T36_n3_quadratic_pos x D hD
  have ht := T37_n3_quartic_tail_bound x D hx h3x
  have hD2 : 0 ≤ D * D := Int.mul_nonneg (by omega) (by omega)
  have hD4 : 0 ≤ (D * D) * (D * D) := Int.mul_nonneg hD2 hD2
  have hx2 : 0 ≤ x * x := Int.mul_nonneg hx hx
  have hx4 : 0 ≤ (x * x) * (x * x) := Int.mul_nonneg hx2 hx2
  have hx6 : 0 ≤ ((x * x) * (x * x)) * (x * x) := Int.mul_nonneg hx4 hx2
  have p1 : 0 ≤ (34 * (D * D) - 128 * (D * x) + 138 * (x * x)) * ((D * D) * (D * D)) :=
    Int.mul_nonneg (by omega) hD4
  have p2 : 0 ≤ (2 * ((D * D) * (D * D)) - 60 * ((x * x) * (x * x))) * (D * D) :=
    Int.mul_nonneg (by omega) hD2
  omega
