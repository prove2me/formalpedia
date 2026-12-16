-- Prove2me | solution 1 for Sublemma.NumberTheory.lift_cover
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T16:45:02.109645+00:00
-- url     : https://prove2.me/submissions/a6d65845-d9b7-429f-94e3-4417324b92d7

import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Fin.Basic
namespace Sublemma.NumberTheory
theorem _root_.solution {M d : ℕ} {z r : ℤ} {x : Fin M}
    (hz : (M : ℤ) ∣ z - (x.val : ℤ)) (hd : d ∣ M)
    (hx : (d : ℤ) ∣ (x.val : ℤ) - r) : (d : ℤ) ∣ z - r := by
  obtain ⟨k, hk⟩ := hd
  obtain ⟨l, hl⟩ := hz
  obtain ⟨n, hn⟩ := hx
  refine ⟨(k : ℤ) * l + n, ?_⟩
  subst hk
  push_cast at hl
  have e : z - r = (z - (x.val : ℤ)) + ((x.val : ℤ) - r) := by omega
  rw [e, hl, hn, Int.mul_add, Int.mul_assoc]
end Sublemma.NumberTheory
