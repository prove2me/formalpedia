-- Prove2me | solution 1 for PeterfalviProblem.primeLineGenerator_pow_p
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:45:58.827658+00:00
-- url     : https://prove2.me/submissions/75b6da06-49ea-4770-92d6-81d2d29102b6

import Definitions.hex_2f.hex_45.Def_PeterfalviProblem_Basic_NormOneUnits
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup

set_option autoImplicit false
open PeterfalviProblem
variable (p q : ℕ) [Fact p.Prime]
namespace PeterfalviProblem
theorem _root_.solution : (primeLineGenerator p q) ^ p = 1 := by
  rw [primeLineGenerator, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul,
    ofAdd_zero, map_one]
end PeterfalviProblem
