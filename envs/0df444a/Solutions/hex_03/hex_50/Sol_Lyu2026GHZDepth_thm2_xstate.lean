-- Prove2me | solution 1 for Lyu2026GHZDepth.thm2_xstate
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T16:38:38.881929+00:00
-- url     : https://prove2.me/submissions/46a2bd9e-426b-4610-b7d0-6c87eb35432a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_76.hex_ac.Def_Lyu2026GHZDepth_Defs
import Theorems.hex_76.hex_8c.Thm_Lyu2026GHZDepth_thm2_if
import Theorems.hex_f0.hex_e9.Thm_Lyu2026GHZDepth_thm2_only_if
import Mathlib

open Finset Lyu2026GHZDepth

open Classical ComplexOrder in
theorem solution {N k : ℕ} (hN : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k < N) {σ : Op N}
    (hpsd : σ.PosSemidef) (htr : σ.trace = 1) (hX : IsSingleCoherenceX σ) :
    IsKProducible k σ ↔
      ∃ (c : QPartition N → ℝ) (s : QPartition N → Finset (Fin N) → ℝ),
        (∀ π, 0 ≤ c π) ∧
        ∑ π ∈ univ.filter (fun π => IsKPartition k π), c π = ‖σ (zeroStr N) (oneStr N)‖ ∧
        ∀ z : Str N,
          ∑ π ∈ univ.filter (fun π => IsKPartition k π), c π * muTilt π (s π) z ≤ (σ z z).re := by
  constructor
  · exact fun h => thm2_only_if hkN h
  · rintro ⟨c, s, hc0, hcs, hpop⟩
    exact thm2_if hN hk1 hkN hpsd htr hX hc0 hcs hpop
