-- Prove2me | solution 1 for DrgCeilingBreakersTwistedGrassmann.twisted_grassmann_global_saturation_all_qe
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:30:41.873809+00:00
-- url     : https://prove2.me/submissions/48562103-d75f-4117-82e5-8484cb0f8e68

import Definitions.hex_c7.hex_22.Def_DrgCeilingBreakersTwistedGrassmann_9E5S2S
import Theorems.hex_00.hex_ac.Thm_DrgCeilingBreakersTwistedGrassmann_mul_pos_of_pos_pos

open DrgCeilingBreakersTwistedGrassmann

theorem solution (q A : Int) (hq : q ≥ 2) (hA : A ≥ 3) :
    let k := q * A * (q * A + 1)
    let a1 := q * q * A + q * A - 1
    let c2 := (q + 1) * (q + 1)
    let x0_2 := 2 * q * q * A - q - 2
    -- 16*c2*(f(x_0) - (a1/4 + 1)) = 4*q*(2*A^2*q*(q^2 - 1) + 6*A*q + 2*A + q + 2) > 0
    4 * x0_2 * (x0_2 - 2 * a1) + 8 * k * (c2 - 2) =
      4 * q * (2 * A * A * q * (q * q - 1) + 6 * A * q + 2 * A + q + 2) ∧
    4 * x0_2 * (x0_2 - 2 * a1) + 8 * k * (c2 - 2) > 0 := by
  dsimp only
  have hid :
      4 * (2 * q * q * A - q - 2) * (2 * q * q * A - q - 2 - 2 * (q * q * A + q * A - 1)) +
        8 * (q * A * (q * A + 1)) * ((q + 1) * (q + 1) - 2) =
      4 * q * (2 * A * A * q * (q * q - 1) + 6 * A * q + 2 * A + q + 2) := by
    grind
  refine ⟨hid, ?_⟩
  rw [hid]
  have hqq : q * q - 1 > 0 := by
    have : (q - 1) * (q + 1) > 0 := mul_pos_of_pos_pos (by omega) (by omega)
    have : (q - 1) * (q + 1) = q * q - 1 := by grind
    omega
  have h1 : 2 * A * A * q * (q * q - 1) > 0 :=
    mul_pos_of_pos_pos (mul_pos_of_pos_pos (mul_pos_of_pos_pos (by omega) (by omega)) (by omega)) hqq
  have h2 : 6 * A * q > 0 := mul_pos_of_pos_pos (by omega) (by omega)
  exact mul_pos_of_pos_pos (by omega) (by omega)
