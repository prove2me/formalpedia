-- Prove2me | solution 2 for DrgCeilingBreakersTwistedGrassmann.twisted_grassmann_global_saturation_all_qe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:33:00.662314+00:00
-- url     : https://prove2.me/submissions/c5f7034e-e38c-4be5-a6f1-eae96825294b

import Mathlib.Tactic
import Definitions.hex_c7.hex_22.Def_DrgCeilingBreakersTwistedGrassmann_9E5S2S
open DrgCeilingBreakersTwistedGrassmann

theorem solution (q A : Int) (hq : q ≥ 2) (hA : A ≥ 3) :
    let k := q * A * (q * A + 1)
    let a1 := q * q * A + q * A - 1
    let c2 := (q + 1) * (q + 1)
    let x0_2 := 2 * q * q * A - q - 2
    4 * x0_2 * (x0_2 - 2 * a1) + 8 * k * (c2 - 2) =
      4 * q * (2 * A * A * q * (q * q - 1) + 6 * A * q + 2 * A + q + 2) ∧
    4 * x0_2 * (x0_2 - 2 * a1) + 8 * k * (c2 - 2) > 0 := by
  intro k a1 c2 x0_2
  have e : 4 * x0_2 * (x0_2 - 2 * a1) + 8 * k * (c2 - 2) =
      4 * q * (2 * A * A * q * (q * q - 1) + 6 * A * q + 2 * A + q + 2) := by
    simp only [k, a1, c2, x0_2]; ring
  refine ⟨e, ?_⟩
  rw [e]
  have h1 : 0 < q := by omega
  have h2 : 0 < A := by omega
  have h3 : 0 < q * q - 1 := by nlinarith
  have : 0 < 2 * A * A * q * (q * q - 1) := by positivity
  positivity
