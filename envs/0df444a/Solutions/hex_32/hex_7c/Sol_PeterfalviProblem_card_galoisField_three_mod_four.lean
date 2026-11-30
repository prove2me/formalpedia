-- Prove2me | solution 1 for PeterfalviProblem.card_galoisField_three_mod_four
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:33:04.036284+00:00
-- url     : https://prove2.me/submissions/5a68cc0f-b242-4967-9127-bcb770434166

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Definitions.hex_18.hex_e5.Def_PeterfalviProblem_Algebra_PaleySet
import Definitions.hex_30.hex_6e.Def_PeterfalviProblem_Statement
import Definitions.hex_2f.hex_45.Def_PeterfalviProblem_Basic_NormOneUnits

set_option autoImplicit false
open PeterfalviProblem
variable (p q : ℕ)
variable {p q}
namespace PeterfalviProblem
theorem _root_.solution (hq0 : q ≠ 0) (hqodd : Odd q)
    [Fintype (GaloisField 3 q)] : Fintype.card (GaloisField 3 q) % 4 = 3 := by
  rw [show Fintype.card (GaloisField 3 q) = 3 ^ q by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 3 q hq0]
  obtain ⟨k, rfl⟩ := hqodd
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num
end PeterfalviProblem
