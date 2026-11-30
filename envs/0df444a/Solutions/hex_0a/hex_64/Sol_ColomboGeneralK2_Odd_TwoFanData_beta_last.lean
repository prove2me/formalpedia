-- Prove2me | solution 1 for ColomboGeneralK2.Odd.TwoFanData.beta_last
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:44:17.987761+00:00
-- url     : https://prove2.me/submissions/08e278e1-095a-4189-87d6-bc73509a7390

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData

set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
namespace ColomboGeneralK2.Odd
namespace TwoFanData
theorem _root_.solution {m : Nat} (D : TwoFanData m) :
    D.beta ⟨m - 1, by have hm := D.hm; omega⟩ =
      ⟨2 * m - 1, by have hm := D.hm; omega⟩ := by
  apply Fin.ext
  change (D.beta ⟨m - 1, by have hm := D.hm; omega⟩ : Nat) = 2 * m - 1
  apply Nat.le_antisymm
  · have hb := (D.beta ⟨m - 1, by have hm := D.hm; omega⟩).isLt
    omega
  · by_contra hnot
    push Not at hnot
    let p : Fin (2 * m) := ⟨(D.beta ⟨m - 1, by have hm := D.hm; omega⟩ : Nat) + 1,
      by have hb := (D.beta ⟨m - 1, by have hm := D.hm; omega⟩).isLt; omega⟩
    obtain ⟨q, hq⟩ := D.merge.rank.surjective p
    rcases q with q | q
    · have hqm : q ≤ ⟨m - 1, by have hm := D.hm; omega⟩ := by
        change (q : Nat) ≤ m - 1
        have hq := q.isLt
        omega
      have hleft := D.merge.left_strict.monotone hqm
      have hpair := D.merge.paired ⟨m - 1, by have hm := D.hm; omega⟩
      have hrightLeft : D.merge.rank (Sum.inl q) <
          D.beta ⟨m - 1, by have hm := D.hm; omega⟩ :=
        lt_of_le_of_lt hleft hpair
      have hlt : D.beta ⟨m - 1, by have hm := D.hm; omega⟩ <
          D.merge.rank (Sum.inl q) := by
        rw [hq]
        change _ < (p : Nat)
        change (D.beta ⟨m - 1, by have hm := D.hm; omega⟩ : Nat) <
          (D.beta ⟨m - 1, by have hm := D.hm; omega⟩ : Nat) + 1
        omega
      exact (not_lt_of_ge hrightLeft.le) hlt
    · have hqm : q ≤ ⟨m - 1, by have hm := D.hm; omega⟩ := by
        change (q : Nat) ≤ m - 1
        have hq := q.isLt
        omega
      have hright := D.merge.right_strict.monotone hqm
      have hlt : D.beta ⟨m - 1, by have hm := D.hm; omega⟩ <
          D.merge.rank (Sum.inr q) := by
        rw [hq]
        change _ < (p : Nat)
        change (D.beta ⟨m - 1, by have hm := D.hm; omega⟩ : Nat) <
          (D.beta ⟨m - 1, by have hm := D.hm; omega⟩ : Nat) + 1
        omega
      exact (not_lt_of_ge hright) hlt
end TwoFanData
end ColomboGeneralK2.Odd
