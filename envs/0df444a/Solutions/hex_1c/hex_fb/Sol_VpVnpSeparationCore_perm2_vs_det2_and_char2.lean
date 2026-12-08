-- Prove2me | solution 1 for VpVnpSeparationCore.perm2_vs_det2_and_char2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T07:35:46.831071+00:00
-- url     : https://prove2.me/submissions/13ac6120-6399-4d86-96f9-aaea4b693793

import Definitions.hex_1b.hex_11.Def_VpVnpSeparationCore_91RAWQ

open VpVnpSeparationCore

theorem solution (M : Mat2) :
    (perm2 M - det2 M = 2 * (M.b * M.c)) ∧
    (perm2 M + det2 M = 2 * (M.a * M.d)) ∧
    ((perm2 M - det2 M) % 2 = 0) := by
  unfold perm2 det2
  refine ⟨by omega, by omega, ?_⟩
  have heq : M.a * M.d + M.b * M.c - (M.a * M.d - M.b * M.c) = 2 * (M.b * M.c) := by omega
  rw [heq]
  exact Int.mul_emod_right 2 (M.b * M.c)
