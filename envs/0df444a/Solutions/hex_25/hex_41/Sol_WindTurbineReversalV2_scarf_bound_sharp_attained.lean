-- Prove2me | solution 1 for WindTurbineReversalV2.scarf_bound_sharp_attained
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:09:49.562353+00:00
-- url     : https://prove2.me/submissions/e7980ce6-1625-4b77-aacf-3b1e2e44bdd6

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem solution (k d δ : Int) (hd : 0 ≤ d) (hlo : -d ≤ δ) (hhi : δ ≤ d) :
    let w : Nat → Int := fun i => if i = 0 then d - δ else d + δ
    let v : Nat → Int := fun i => if i = 0 then k - d else k + d
    let Ek := wSum w (fun i => ipos (v i - k)) 2 - ipos (wSum w v 2 - totW w 2 * k)
    let VarSum := totW w 2 * wSum w (fun i => v i * v i) 2 - wSum w v 2 * wSum w v 2
    0 ≤ w 0 ∧ 0 ≤ w 1 ∧
    totW w 2 = 2 * d ∧
    wSum w v 2 = 2 * d * (k + δ) ∧
    4 * Ek * Ek + 4 * iabs (wSum w v 2 - totW w 2 * k) * Ek = VarSum := by
  refine ⟨by dsimp only; omega, by dsimp only; omega, ?_, ?_, ?_⟩
  · simp only [totW]; grind
  · simp only [wSum]; grind
  · simp only [totW, wSum, ipos, iabs, Nat.one_ne_zero, ↓reduceIte]
    by_cases h0 : d = 0
    · subst h0
      have hd0 : δ = 0 := by omega
      subst hd0
      simp
    · have h1 : ¬ (0 ≤ k - d - k) := by omega
      have h2 : 0 ≤ k + d - k := by omega
      simp only [h1, h2, ↓reduceIte]
      have hmk : (0 + (d - δ) * (k - d) + (d + δ) * (k + d)) - (0 + (d - δ) + (d + δ)) * k = 2 * d * δ := by grind
      rw [hmk]
      by_cases hδ : 0 ≤ δ
      · have hpos : 0 ≤ 2 * d * δ := Int.mul_nonneg (by omega) hδ
        simp only [hpos, ↓reduceIte]
        grind
      · have hneg : ¬ (0 ≤ 2 * d * δ) := by
          have hmul : 0 < 2 * d * (-δ) := Int.mul_pos (by omega) (by omega)
          have hfl : 2 * d * (-δ) = -(2 * d * δ) := by grind
          omega
        simp only [hneg, ↓reduceIte]
        grind
