-- Prove2me | solution 2 for CartanKillingClosureChevalleyRicci.thm22_F4_RG_exact_brackets
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:11:23.026302+00:00
-- url     : https://prove2.me/submissions/7cab4a37-dbe9-4ced-836e-3fc168a3fecf

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem solution :
    let p1 (u v : Int) := 1680 * u * u - 15827 * u * v + 22301 * v * v
    let p2 (u v : Int) := 384 * u * u - 7118 * u * v + 15601 * v * v
    let p3 (u v : Int) := 19344 * u * u - 547729 * u * v + 1544364 * v * v
    -- Also certify g = 27/10 directly via mat_F4_RG 27 10:
    let M27 := mat_F4_RG 27 10
    let den27 : Int := 48 * 100 * (27 * 27 + 400) * (3 * 27 * 27 + 400)
    let p27 (u v : Int) := den27 * den27 * u * u - den27 * M27.tr * u * v + M27.det * v * v
    p1 1724847 1000000 > 0 ∧ p1 1724848 1000000 < 0 ∧
    p2 2539747 1000000 > 0 ∧ p2 2539748 1000000 < 0 ∧
    p27 3001149 1000000 > 0 ∧ p27 3001150 1000000 < 0 ∧
    p3 3175762 1000000 > 0 ∧ p3 3175763 1000000 < 0 := by
  decide
