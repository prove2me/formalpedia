-- Prove2me | solution 1 for DualMoments.RiskPremium.eq_3_2
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-04T04:08:41.822431+00:00
-- url     : https://prove2.me/submissions/77e89bce-78df-4d5f-82a1-eb481005934f

import Mathlib
import Definitions.hex_8e.hex_ef.Def_DualMoments_RiskPremium_Model

open DualMoments DualMoments.RiskPremium

namespace P2MHole01_d219f4d6
theorem solution (h : ℝ → ℝ) (hh : WeightingStanding h) (p0 w0 : ℝ) :
  rduValue id h (lotA p0 w0) = h p0 * (w0 - (1 : ℝ)) + ((1 : ℝ) - h p0) * (w0 + (1 : ℝ)) := by
  obtain ⟨hC2, hmaps, h0, h1, hpos⟩ := hh
  simp [rduValue, Lottery.cum, Lottery.cumBefore, lotA, Finset.sum_filter, Fin.sum_univ_succ]
  rw [h0, h1]
  ring
end P2MHole01_d219f4d6

/-- Step 1: the DT evaluation (3.1) of lottery `A`, with `h 0 = 0` and `h 1 = 1` from the
standing assumptions. -/
lemma valA (h : ℝ → ℝ) (hh : WeightingStanding h) (p0 w0 : ℝ) :
    rduValue id h (lotA p0 w0) = h p0 * (w0 - 1) + (1 - h p0) * (w0 + 1) := by
  (first | exact P2MHole01_d219f4d6.solution h hh p0 w0 | (apply P2MHole01_d219f4d6.solution <;> assumption))

namespace P2MHole02_97f25e0c
theorem solution (h : ℝ → ℝ) (hh : WeightingStanding h) (p0 w0 ε x : ℝ) :
  rduValue id h (lotB p0 ε w0 x) =
    h (p0 - ε) * (w0 - (1 : ℝ)) + (h (p0 + ε) - h (p0 - ε)) * (w0 + x) +
      ((1 : ℝ) - h (p0 + ε)) * (w0 + (1 : ℝ)) := by
  have e1 : p0 - ε + 2 * ε = p0 + ε := by ring
  have e2 : p0 - ε + (2 * ε + (1 - p0 - ε)) = 1 := by ring
  simp [rduValue, Lottery.cum, Lottery.cumBefore, lotB, Finset.sum_filter, Fin.sum_univ_succ]
  rw [e1, e2, hh.2.2.1, hh.2.2.2.1]
  ring
end P2MHole02_97f25e0c

/-- Step 2: the DT evaluation (3.1) of lottery `B` with middle outcome `w0 + x` left symbolic. -/
-- riskiest
lemma valB (h : ℝ → ℝ) (hh : WeightingStanding h) (p0 w0 ε x : ℝ) :
    rduValue id h (lotB p0 ε w0 x) =
      h (p0 - ε) * (w0 - 1) + (h (p0 + ε) - h (p0 - ε)) * (w0 + x) +
        (1 - h (p0 + ε)) * (w0 + 1) := by
  (first | exact P2MHole02_97f25e0c.solution h hh p0 w0 ε x | (apply P2MHole02_97f25e0c.solution <;> assumption))

theorem solution (h : ℝ → ℝ) (hh : WeightingStanding h) (p0 w0 ε₁ ρ : ℝ) (hf : Feasible p0 ε₁) :
    IsDTPremium h p0 w0 ε₁ ρ ↔
      (-1 < -ρ ∧ -ρ < 1 ∧
        h p0 * (w0 - 1) + (1 - h p0) * (w0 + 1) =
          h (p0 - ε₁) * (w0 - 1) + (h (p0 + ε₁) - h (p0 - ε₁)) * (w0 - ρ) +
            (1 - h (p0 + ε₁)) * (w0 + 1)) := by
  have hA : rduValue id h (lotA p0 w0) = h p0 * (w0 - 1) + (1 - h p0) * (w0 + 1) :=
    valA h hh p0 w0
  have hB : rduValue id h (lotB p0 ε₁ w0 (-ρ)) =
      h (p0 - ε₁) * (w0 - 1) + (h (p0 + ε₁) - h (p0 - ε₁)) * (w0 - ρ) +
        (1 - h (p0 + ε₁)) * (w0 + 1) := by
    rw [valB h hh p0 w0 ε₁ (-ρ)]
    ring
  simp only [IsDTPremium]
  constructor
  · rintro ⟨h1, h2, heq⟩
    rw [hA, hB] at heq
    exact ⟨h1, h2, heq⟩
  · rintro ⟨h1, h2, heq⟩
    rw [hA, hB]
    exact ⟨h1, h2, heq⟩
