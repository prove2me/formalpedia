-- Prove2me | solution 1 for MindUpload.OrderedMotifs.exactTripleCountFromTwoPairTotals
-- status  : ACCEPTED   (prove)
-- author  : @carey
-- created : 2026-12-13T19:26:34.028821+00:00
-- url     : https://prove2.me/submissions/7a982e4a-c81f-4515-b96c-2c9305405224

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem solution (A C X Y Z : ℤ) :
    (∃ p q r s : ℤ, 0 ≤ p ∧ p ≤ q ∧ q ≤ A ∧ 0 ≤ s ∧ s ≤ r ∧ r ≤ C ∧
      p+q = X ∧ r+s = Y ∧ p*r+q*s = Z) ↔
    (∃ u v : ℤ, 0 ≤ u ∧ u ≤ X ∧ u ≤ 2*A-X ∧ 2 ∣ X-u ∧
      0 ≤ v ∧ v ≤ Y ∧ v ≤ 2*C-Y ∧ 2 ∣ Y-v ∧ 2*Z = X*Y-u*v) := by
  constructor
  · -- u, v are the gaps between the two B events' counts.
    rintro ⟨p, q, r, s, hp, hpq, hqA, hs, hsr, hrC, hX, hY, hZ⟩
    refine ⟨q - p, r - s, by omega, by omega, by omega, ⟨p, by omega⟩,
      by omega, by omega, by omega, ⟨s, by omega⟩, ?_⟩
    subst hX hY hZ
    ring
  · -- Parity gives X = 2a + u and Y = 2b + v; split each total around its gap.
    rintro ⟨u, v, hu, huX, huA, ⟨a, ha⟩, hv, hvY, hvC, ⟨b, hb⟩, hZ⟩
    refine ⟨a, a + u, b + v, b, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, ?_⟩
    have hX : X = 2 * a + u := by omega
    have hY : Y = 2 * b + v := by omega
    subst hX hY
    -- The product identity holds only after doubling, so prove that and cancel the 2.
    have h2 : 2 * (a * (b + v) + (a + u) * b) = 2 * Z := by rw [hZ]; ring
    exact mul_left_cancel₀ two_ne_zero h2
