-- Prove2me | solution 2 for NevoPeevaHallEngine.indepJoin_eq_internal_or_residual
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:58:32.865581+00:00
-- url     : https://prove2.me/submissions/f1b03669-487c-42f8-a42e-18e7be894ac8

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P
import Theorems.hex_d0.hex_01.Thm_NevoPeevaHallEngine_indep_disjoint_neighbor

open NevoPeevaHallEngine

theorem solution {n : Nat} (G : SimpleGraph n)
    (z W : Fin n → Bool) (hW : IsIndep G W) (v : Fin n) :
    indepJoin G z W v = (internalComplement G z W v || residualPart G z W v) := by
  unfold indepJoin internalComplement residualPart
  cases hz : z v <;> cases hWv : W v
  · simp
  · simp
  · simp
  · have hNW : neighbor G W v = false := indep_disjoint_neighbor G W hW v hWv
    rw [hNW]; simp
