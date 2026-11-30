-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.pf_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:51:23.381477+00:00
-- url     : https://prove2.me/submissions/7b14c924-3961-4e49-ba01-58827d1c9ccc

import Definitions.hex_c8.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeRatioConsecutive
import Definitions.hex_c7.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairCount
import Definitions.hex_fe.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_UpperCountOfTopRows
import Definitions.hex_35.hex_72.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairFacts
import Theorems.hex_fc.hex_2b.Thm_Formalism_MainNotions_ColumnSystems_Pf_pf_d_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Finset
variable {s r : ℕ} {A : ℕ} {Ai Ci : Fin s → ℕ} {mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ} {lam : Fin r → ℤ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (h : IsPair A Ai Ci mu lam) (hr : s + 1 ≤ r) (La : ℝ)
    (hK : ∀ i : Fin s, (Ci i : ℝ) * (1 - La / ((r : ℝ) + 1)) ≤ ((pairN (s := s) lam i : ℤ) : ℝ)) :
    ((pairD mu lam : ℤ) : ℝ) ≤ ((pairC mu s : ℤ) : ℝ) + La / ((r : ℝ) + 1) * ∑ i, (Ci i : ℝ) := by
  have h1 := pf_d_le h hr
  have h2 : ((pairD mu lam : ℤ) : ℝ) ≤ ((pairC mu s : ℤ) : ℝ) + ∑ i, (Ci i : ℝ) - ∑ i : Fin s, ((pairN (s := s) lam i : ℤ) : ℝ) := by
    have := (Int.cast_le (R := ℝ)).2 h1
    push_cast at this
    exact this
  have h3 : ∑ i : Fin s, (Ci i : ℝ) * (1 - La / ((r : ℝ) + 1)) ≤ ∑ i : Fin s, ((pairN (s := s) lam i : ℤ) : ℝ) :=
    Finset.sum_le_sum fun i _ => hK i
  have h4 : ∑ i : Fin s, (Ci i : ℝ) * (1 - La / ((r : ℝ) + 1)) =
      ∑ i, (Ci i : ℝ) - La / ((r : ℝ) + 1) * ∑ i, (Ci i : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith
end Formalism.MainNotions.ColumnSystems.Pf
