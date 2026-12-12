-- Prove2me | solution 1 for SandpileSharpHessianExt.kalinin_barrier_16x_admissible
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:18:07.506227+00:00
-- url     : https://prove2.me/submissions/569f8795-4d17-414b-aa01-5e17d4cd48a8

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem solution
    (S c ε : Int) (hε : 0 < ε) (h4c : 4 * c + ε < S) :
    let α := -2 * c
    let β := -2 * c - ε
    let γ := -2 * c
    (-S < 2 * α) ∧ (-S < 2 * γ) ∧ (-2 * S < α + γ + 2 * β) ∧ (0 < α + γ - 2 * β) :=
  ⟨by omega, by omega, by omega, by omega⟩
