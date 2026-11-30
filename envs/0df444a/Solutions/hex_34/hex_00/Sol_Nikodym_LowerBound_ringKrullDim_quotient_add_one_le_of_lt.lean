-- Prove2me | solution 1 for Nikodym.LowerBound.ringKrullDim_quotient_add_one_le_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:18:22.051404+00:00
-- url     : https://prove2.me/submissions/53654103-9fe6-4960-9637-80dfb0f0561e

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable {R : Type*} [CommRing R]
namespace Nikodym.LowerBound
theorem _root_.solution {I J : Ideal R} [I.IsPrime] (h : I < J) :
    ringKrullDim (R ⧸ J) + 1 ≤ ringKrullDim (R ⧸ I) := by
  obtain ⟨x, hxJ, hxI⟩ := SetLike.exists_of_lt h
  have hx : Ideal.Quotient.mk I x ∈ nonZeroDivisors (R ⧸ I) :=
    mem_nonZeroDivisors_of_ne_zero (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem])
  rw [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE h.le).symm]
  refine ringKrullDim_succ_le_of_surjective _ Ideal.Quotient.mk_surjective hx ?_
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_map_of_mem _ hxJ
end Nikodym.LowerBound
