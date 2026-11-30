-- Prove2me | solution 1 for PeterfalviProblem.mem_normOneUnits_iff_isSquare
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:46:56.735562+00:00
-- url     : https://prove2.me/submissions/7124377c-a256-436f-a516-8bb391ca1cae

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Definitions.hex_18.hex_e5.Def_PeterfalviProblem_Algebra_PaleySet
import Definitions.hex_30.hex_6e.Def_PeterfalviProblem_Statement
import Definitions.hex_2f.hex_45.Def_PeterfalviProblem_Basic_NormOneUnits
import Theorems.hex_b6.hex_f1.Thm_PeterfalviProblem_mem_normOneUnits_iff_normN

set_option autoImplicit false
open PeterfalviProblem
variable (p q : ℕ)
variable {p q}
namespace PeterfalviProblem
theorem _root_.solution [Fact p.Prime] (hp : p = 3) (hq : q ≠ 0)
    (u : (GaloisField p q)ˣ) :
    u ∈ normOneUnits p q ↔ IsSquare ((u : GaloisField p q)) := by
  subst hp
  let : Fintype (GaloisField 3 q) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 3 q) = 3 ^ q := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 q hq
  have hchar2 : ringChar (GaloisField 3 q) ≠ 2 := by
    rw [ringChar.eq (GaloisField 3 q) 3]
    norm_num
  have hnorm : normN 3 q (u : GaloisField 3 q) =
      (u : GaloisField 3 q) ^ (Fintype.card (GaloisField 3 q) / 2) := by
    rw [normN, Finset.prod_pow_eq_pow_sum, hcard]
    congr 1
    have hgeom : ∑ i ∈ Finset.range q, 3 ^ i = (3 ^ q - 1) / (3 - 1) :=
      Nat.geomSum_eq (by norm_num) q
    have hodd : 3 ^ q % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
    omega
  rw [mem_normOneUnits_iff_normN 3 q hq u, hnorm,
    ← FiniteField.isSquare_iff hchar2 u.ne_zero]
end PeterfalviProblem
