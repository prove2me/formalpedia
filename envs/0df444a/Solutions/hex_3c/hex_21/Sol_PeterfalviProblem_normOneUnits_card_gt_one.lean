-- Prove2me | solution 1 for PeterfalviProblem.normOneUnits_card_gt_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:45:43.964802+00:00
-- url     : https://prove2.me/submissions/d142bc7b-5713-4195-9339-dc15aeac8198

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Definitions.hex_18.hex_e5.Def_PeterfalviProblem_Algebra_PaleySet
import Definitions.hex_30.hex_6e.Def_PeterfalviProblem_Statement
import Definitions.hex_2f.hex_45.Def_PeterfalviProblem_Basic_NormOneUnits
import Theorems.hex_d1.hex_c0.Thm_PeterfalviProblem_normOneUnits_card

set_option autoImplicit false
open PeterfalviProblem
variable (p q : ℕ)
namespace PeterfalviProblem
theorem _root_.solution [Fact p.Prime] (hq : 1 < q) :
    1 < Nat.card (normOneUnits p q) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [normOneUnits_card p q (by omega), ← Nat.geomSum_eq hp2 q]
  have hle : (∑ k ∈ Finset.range 2, p ^ k) ≤ ∑ k ∈ Finset.range q, p ^ k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hq)
      (fun _ _ _ => Nat.zero_le _)
  have htwo : 1 < (∑ k ∈ Finset.range 2, p ^ k) := by
    simp
    omega
  exact htwo.trans_le hle
end PeterfalviProblem
