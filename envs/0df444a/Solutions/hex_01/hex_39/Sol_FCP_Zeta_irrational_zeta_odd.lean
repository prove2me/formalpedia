-- Prove2me | solution 1 for FCP.Zeta.irrational_zeta_odd
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T11:23:50.756511+00:00
-- url     : https://prove2.me/submissions/a9554c2f-4643-4682-a55b-5c430fb9ae4f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_24.hex_67.Thm_OAI_NumberTheory_Transcendence_MixedTate_RiemannZetaValues_irrational_odd

theorem solution (n : ℕ) (hn : 0 < n) :
    ∃ x : ℝ, Irrational x ∧ riemannZeta (2 * n + 1) = x :=
  OAI.NumberTheory.Transcendence.MixedTate.RiemannZetaValues.irrational_odd n hn
