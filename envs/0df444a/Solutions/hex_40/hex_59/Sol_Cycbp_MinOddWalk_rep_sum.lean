-- Prove2me | solution 1 for Cycbp.MinOddWalk.rep_sum
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:49:05.643351+00:00
-- url     : https://prove2.me/submissions/9ee84e38-f156-444e-b188-81d981d94815

import Definitions.hex_cc.hex_fd.Def_FMS1_Even_Upper_NonBip_RepSum
import Theorems.hex_34.hex_2f.Thm_Cycbp_MinOddWalk_rep_odd
import Theorems.hex_19.hex_44.Thm_Cycbp_RepSumAux_rep_sum_lt

namespace Cycbp

universe u

namespace RepSumAux

variable {V : Type u}

theorem odd_gap {G : SimpleGraph V} {x y : V} {L : ℕ} {u : ℕ → V} (h : MinOddWalk G x y L u)
    {p q : ℕ} (hpq : p < q) (hq : q ≤ L) (he : u p = u q) : (q - p) % 2 = 1 :=
  Nat.odd_iff.mp (h.rep_odd hpq hq he)

end RepSumAux

end Cycbp

namespace Cycbp.MinOddWalk
end Cycbp.MinOddWalk
open Cycbp
universe u

open Cycbp.MinOddWalk in
open RepSumAux in
theorem solution {V : Type u} {G : SimpleGraph V} {x y : V} {L : ℕ} {u : ℕ → V}
    (h : MinOddWalk G x y L u) {p q p' q' : ℕ} (hpq : p < q) (hq : q ≤ L) (he : u p = u q)
    (hpq' : p' < q') (hq' : q' ≤ L) (he' : u p' = u q') : p + q = p' + q' := by
  rcases lt_trichotomy p p' with hpp | hpp | hpp
  · exact rep_sum_lt h hpq hq he hpq' hq' he' hpp
  · subst hpp
    have o1 := odd_gap h hpq hq he
    have o2 := odd_gap h hpq' hq' he'
    rcases lt_trichotomy q q' with hc | hc | hc
    · have := odd_gap h hc hq' (by rw [← he, he'])
      omega
    · rw [hc]
    · have := odd_gap h hc hq (by rw [← he', he])
      omega
  · exact (rep_sum_lt h hpq' hq' he' hpq hq he hpp).symm
