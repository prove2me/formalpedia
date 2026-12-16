-- Prove2me | solution 1 for PrescribedPointCount.exists_isElliptic_trace_eq_of_not_dvd_pos
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T00:33:14.827478+00:00
-- url     : https://prove2.me/submissions/941380c3-7a3f-4daf-af09-8019ca1e191a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_55.hex_04.Thm_PrescribedPointCount_exists_isElliptic_trace_eq_of_not_dvd_pos_p2
import Theorems.hex_47.hex_78.Thm_PrescribedPointCount_exists_isElliptic_trace_eq_of_not_dvd_pos_pge3
open PrescribedPointCount

theorem solution (p : ℕ) [Fact p.Prime] (t : ℤ)
    (ht : t ^ 2 ≤ 4 * (p : ℤ)) (hpt : ¬ (p : ℤ) ∣ t) (hpos : 0 < t) :
    ∃ E : WeierstrassCurve (ZMod p), E.IsElliptic ∧
      (p : ℤ) + 1 - (Nat.card E.toAffine.Point : ℤ) = t := by
  by_cases hp2 : p = 2
  · exact exists_isElliptic_trace_eq_of_not_dvd_pos_p2 p t ht hpt hpos hp2
  · have hp3 : 3 ≤ p := by
      have h2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      omega
    exact exists_isElliptic_trace_eq_of_not_dvd_pos_pge3 p t ht hpt hpos hp3
