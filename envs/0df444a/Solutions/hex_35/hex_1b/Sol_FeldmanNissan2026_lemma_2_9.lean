-- Prove2me | solution 1 for FeldmanNissan2026.lemma_2_9
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:56:27.166776+00:00
-- url     : https://prove2.me/submissions/ea48158b-badf-4104-bf05-b9cf1d74587f

import Definitions.hex_b1.hex_bd.Def_FeldmanNissan2026_Defs
import Mathlib

open FeldmanNissan2026

theorem solution {m : ℕ} (v : Fin m → ℝ) (A B : Finset (Fin m)) (h : Disjoint A B) :
    mu2 v (A ∪ B) ≤ (val v A + val v B) / 2 := by
  unfold mu2
  apply Finset.sup'_le
  intro C hC
  have hC' : C ⊆ A ∪ B := Finset.mem_powerset.1 hC
  have hsum : val v C + val v ((A ∪ B) \ C) = val v A + val v B := by
    unfold val
    rw [add_comm, Finset.sum_sdiff hC', Finset.sum_union h]
  have h1 := min_le_left (val v C) (val v ((A ∪ B) \ C))
  have h2 := min_le_right (val v C) (val v ((A ∪ B) \ C))
  linarith
