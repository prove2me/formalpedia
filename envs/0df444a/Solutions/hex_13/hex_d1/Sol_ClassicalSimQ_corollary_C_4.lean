-- Prove2me | solution 1 for ClassicalSimQ.corollary_C_4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:39:57.814+00:00
-- url     : https://prove2.me/submissions/1e23a7a2-cbff-4227-a2d5-0e6f90e1f2e4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_11.hex_b7.Def_ClassicalSimQ_BellSim
import Definitions.hex_12.hex_23.Def_ObliviousRSP_maxEnt
import Definitions.hex_48.hex_99.Def_ClassicalSimQ_Ccl
import Theorems.hex_cf.hex_c9.Thm_ClassicalSimQ_proposition_C_2
import Theorems.hex_af.hex_41.Thm_ClassicalSimQ_theorem_B_1

open ClassicalSimQ
universe u

/-- **Corollary C.4** (higher-dimensional maximally entangled states; de Gois, Santos and Vieira,
arXiv:2609.04182v1, p. 36). For every `d ≥ 4`, the local measurement statistics of `|Φ_d⟩` do not
admit an exact classical simulation with any finite message dimension. -/
theorem solution (d : ℕ) (hd : 4 ≤ d) (dC : ℕ) :
    ¬ SimBell.{u} d d dC (ObliviousRSP.maxEnt (Fin d)) := by
  intro h
  obtain ⟨dC', _, hS⟩ := proposition_C_2.{u} d (by omega) dC h
  have hle : Ccl.{u} d ≤ (dC' : ℕ∞) := sInf_le ⟨dC', rfl, hS⟩
  rw [theorem_B_1.{u}.2 d hd, top_le_iff] at hle
  exact ENat.natCast_ne_top dC' hle
