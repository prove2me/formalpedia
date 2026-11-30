-- Prove2me | solution 2 for GRH.primitive_nonprincipal_LFunction_nonzero_below_record
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-29T12:17:28.328912+00:00
-- url     : https://prove2.me/submissions/920c82eb-6c68-4191-a474-57951eb75ab5

import Mathlib
import Theorems.hex_12.hex_ce.Thm_GRH_dirichlet_zero_free_bound
theorem solution (d : ℕ) [NeZero d] (ψ : DirichletCharacter ℂ d) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (s : ℂ) (hl : (1/2:ℝ) < s.re) (hr : s.re ≤ (0.8749570698:ℝ)) :
    ψ.LFunction s ≠ 0 := GRH.dirichlet_zero_free_bound ψ hl (fun h => hψ h.1)
