-- Prove2me | solution 1 for Cycbp.MinOddWalk.rep_odd
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:48:10.112528+00:00
-- url     : https://prove2.me/submissions/0fc4ddba-a2de-4fb5-9a27-3e88e7395770

import Definitions.hex_9f.hex_62.Def_FMS1_Even_Upper_NonBip_Fold

namespace Cycbp.MinOddWalk
end Cycbp.MinOddWalk
open Cycbp
universe u

open Cycbp.MinOddWalk in
theorem solution {V : Type u} {G : SimpleGraph V} {x y : V} {L : ℕ} {u : ℕ → V}
    (h : MinOddWalk G x y L u) {p q : ℕ} (hpq : p < q) (hq : q ≤ L) (he : u p = u q) :
    Odd (q - p) := by
  by_contra hodd
  rw [Nat.not_odd_iff_even] at hodd
  set d := q - p with hd
  let u' : ℕ → V := fun t => if t < p then u t else u (t + d)
  have hwalk : WalkFn G (L - d) u' := by
    intro t ht
    simp only [u']
    by_cases h1 : t + 1 < p
    · rw [if_pos (by omega), if_pos h1]
      exact h.walk t (by omega)
    · by_cases h2 : t < p
      · rw [if_pos h2, if_neg h1]
        have : t + 1 + d = q := by omega
        rw [this, ← he, show p = t + 1 by omega]
        exact h.walk t (by omega)
      · rw [if_neg h2, if_neg h1, show t + 1 + d = t + d + 1 by omega]
        exact h.walk (t + d) (by omega)
  have h0 : u' 0 = x := by
    simp only [u']
    by_cases h0 : 0 < p
    · rw [if_pos h0, h.start]
    · rw [if_neg h0, show 0 + d = q by omega, ← he, show p = 0 by omega, h.start]
  have hL : u' (L - d) = y := by
    simp only [u']
    rw [if_neg (by omega), show L - d + d = L by omega, h.stop]
  have hO : Odd (L - d) := by
    obtain ⟨k, hk⟩ := h.odd
    obtain ⟨m, hm⟩ := hodd
    exact ⟨k - m, by omega⟩
  have := h.min (L - d) u' hO hwalk h0 hL
  omega
