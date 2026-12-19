-- Prove2me | solution 1 for AirrW2CubeIncreasingMix.glauber_reversible_on_A
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-18T18:54:20.873628+00:00
-- url     : https://prove2.me/submissions/6b8573ba-d1bd-403d-939d-75794b066819

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_7a.hex_9c.Def_AirrW2CubeIncreasingMix

open Finset
open AirrW2CubeIncreasingMix

theorem solution {n : ℕ} (A : Finset (CubePoint n))
    (x y : CubePoint n) (hx : x ∈ A) (hy : y ∈ A) :
    glauberP A x y = glauberP A y x := by
  by_cases hxy : x = y
  · subst hxy; rfl
  · have hyx : y ≠ x := Ne.symm hxy
    unfold glauberP
    simp only [hxy, hyx, ne_eq, not_false_eq_true, ↓reduceIte, hx, hy, and_true]
    have hset : Finset.univ.filter (fun i : Fin n => setBit x i (!(x i)) = y) =
        Finset.univ.filter (fun i : Fin n => setBit y i (!(y i)) = x) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        rw [← h]
        exact setBit_not_invol x i
      · intro h
        rw [← h]
        exact setBit_not_invol y i
    rw [hset]
