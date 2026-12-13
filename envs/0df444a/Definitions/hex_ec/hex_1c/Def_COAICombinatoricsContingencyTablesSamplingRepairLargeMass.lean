-- Prove2me | Definitions.hex_ec.hex_1c.Def_COAICombinatoricsContingencyTablesSamplingRepairLargeMass
-- name    : COAICombinatoricsContingencyTablesSamplingRepairLargeMass
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T05:11:43.466158+00:00
-- url     : https://prove2.me/theorems/ec1c250b-c43f-5bb6-a415-5bcf5723c803
-- title:
--   Contingency COAICombinatoricsContingencyTablesSamplingRepairLargeMass
-- statement:
--   Part of the contingency-table chain construction (energy comparisons and the 152*d^5 inverse-gap bound for the ideal auxiliary chain, d=10+(m+1)(n+1), U=2, L=100d^2), mvp593/math contingency-tables retargeted to Lean v4.33.1.
-- source:
--   mvp593/math contingency-tables/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames, Bool.eq_true_of_ne_false removal, convert fixes; CommonBases custom tactics control/cc/ec expanded to repeat-first blocks and file split for 1MiB cap).

import Definitions.hex_b0.hex_40.Def_COAICombinatoricsContingencyTablesSamplingSmallProfileRepair

namespace OAI

/-! # A repair adds at most one unit outside the retained small cells -/

namespace ContingencyTables.SmallGraphProfiles

open scoped BigOperators Classical
open PhysicalCompletionFibres FirstPaperProfiles SmallContextFibres PaddedCompletions

universe u
variable {I J : Type u} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

omit [Fintype I] [Fintype J] in
lemma repair_large_value (small : I → J → Bool) (B : I → J → ℕ)
    (z : SmallProfile small) (s t : I×J)
    (hd : IsDefect (smallView small z false) (smallQ small B z) s t)
    (ht : small t.1 t.2=true) (i : I) (j : J) (hij : small i j=false) :
    repairMatrix (smallView small z false) s t i j = if i=t.1 ∧ j=s.2 then 1 else 0 := by
  have hne : ¬(i=t.1 ∧ j=t.2) := by
    rintro ⟨rfl,rfl⟩
    rw [ht] at hij
    contradiction
  have he := repairMatrix_cast hd i j
  have hz : smallView small z false i j=0 := by simp [smallView,hij]
  simp only [transferInt,hz,if_neg hne,Nat.cast_zero,sub_zero,zero_add] at he
  split_ifs at he ⊢ <;> omega

omit [Fintype I] in
lemma repair_large_row_le_one (small : I → J → Bool) (B : I → J → ℕ)
    (z : SmallProfile small) (s t : I×J)
    (hd : IsDefect (smallView small z false) (smallQ small B z) s t)
    (ht : small t.1 t.2=true) (i : I) :
    largeRow small (repairMatrix (smallView small z false) s t) i ≤ 1 := by
  unfold largeRow
  calc
    _ ≤ ∑ j : J,if j=s.2 then 1 else 0 := by
      apply Finset.sum_le_sum
      intro j _
      cases hs : small i j
      · rw [if_neg Bool.false_ne_true,repair_large_value small B z s t hd ht i j hs]
        split_ifs <;> simp_all
      · simp only [ite_true]
        split_ifs <;> simp_all
    _ = _ := by simp

omit [Fintype J] in
lemma repair_large_column_le_one (small : I → J → Bool) (B : I → J → ℕ)
    (z : SmallProfile small) (s t : I×J)
    (hd : IsDefect (smallView small z false) (smallQ small B z) s t)
    (ht : small t.1 t.2=true) (j : J) :
    largeColumnView small (repairMatrix (smallView small z false) s t) j ≤ 1 := by
  unfold largeColumnView
  calc
    _ ≤ ∑ i : I,if i=t.1 then 1 else 0 := by
      apply Finset.sum_le_sum
      intro i _
      cases hs : small i j
      · rw [if_neg Bool.false_ne_true,repair_large_value small B z s t hd ht i j hs]
        split_ifs <;> simp_all
      · simp only [ite_true]
        split_ifs <;> simp_all
    _ = _ := by simp

end ContingencyTables.SmallGraphProfiles

end OAI


