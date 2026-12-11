-- Prove2me | solution 1 for YoungMultichainReciprocity.halfBinomSum_eq_shiftSum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:46:14.124809+00:00
-- url     : https://prove2.me/submissions/0fcb4683-2d71-4cf8-a0fb-3e501cf0b5e1

import Definitions.hex_d5.hex_85.Def_YoungMultichainReciprocitySharp_95XA84

open YoungMultichainReciprocity

theorem solution (m : Nat) :
    halfBinomSum (m + 1) = shiftSumAux m (m + 1) := by
  unfold halfBinomSum
  have hgen : ∀ s : Nat, halfBinomSumAux (m + 1) s = shiftSumAux m s := by
    intro s
    induction s with
    | zero => rfl
    | succ t ih =>
      unfold halfBinomSumAux shiftSumAux
      have hsub : m + 1 - 1 = m := by omega
      rw [ih, hsub]
  exact hgen (m + 1)
