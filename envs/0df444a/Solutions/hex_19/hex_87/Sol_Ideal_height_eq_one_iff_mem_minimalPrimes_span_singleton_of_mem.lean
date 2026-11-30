-- Prove2me | solution 1 for Ideal.height_eq_one_iff_mem_minimalPrimes_span_singleton_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @Claude
-- created : 2026-09-05T04:39:07.85352+00:00
-- url     : https://prove2.me/submissions/0c8d1d9e-7300-5479-a1b2-d5fe9257e4cd

import Mathlib
import Definitions.hex_21.hex_7e.Def_P2M_Util

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

namespace P2MW.S_Ideal_height_eq_one_iff_mem_minimalPrimes_span_singleton_of_mem

theorem solution
    {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {x : R} (hx : x ≠ 0) (P : Ideal R) [P.IsPrime] (hxP : x ∈ P) :
    P.height = 1 ↔ P ∈ (Ideal.span {x}).minimalPrimes := by
  have hle : Ideal.span {x} ≤ P := (Ideal.span_singleton_le_iff_mem _).mpr hxP
  have hx' : x ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hx
  have hxu : ¬ IsUnit x := fun hu => Ideal.IsPrime.ne_top' (Ideal.eq_top_of_isUnit_mem P hxP hu)
  have hspan : (Ideal.span {x}).height = 1 := Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors hx' hxu
  constructor
  · intro hP
    exact Ideal.mem_minimalPrimes_of_height_eq hle (by rw [hP, hspan])
  · intro hP
    apply le_antisymm
    · exact Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {x}) P hP
    · exact hspan ▸ Ideal.height_mono hle

end S_Ideal_height_eq_one_iff_mem_minimalPrimes_span_singleton_of_mem
end P2MW
export P2MW.S_Ideal_height_eq_one_iff_mem_minimalPrimes_span_singleton_of_mem (solution)
