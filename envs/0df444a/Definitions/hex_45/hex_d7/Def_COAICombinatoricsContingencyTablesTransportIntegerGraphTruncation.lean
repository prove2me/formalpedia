-- Prove2me | Definitions.hex_45.hex_d7.Def_COAICombinatoricsContingencyTablesTransportIntegerGraphTruncation
-- name    : COAICombinatoricsContingencyTablesTransportIntegerGraphTruncation
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T04:30:11.225941+00:00
-- url     : https://prove2.me/theorems/45d7fd47-2df0-55c0-9573-90cc7ba15d7e
-- title:
--   Contingency COAICombinatoricsContingencyTablesTransportIntegerGraphTruncation
-- statement:
--   Part of the contingency-table chain construction (energy comparisons and the 152*d^5 inverse-gap bound for the ideal auxiliary chain, d=10+(m+1)(n+1), U=2, L=100d^2), mvp593/math contingency-tables retargeted to Lean v4.33.1.
-- source:
--   mvp593/math contingency-tables/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames, Bool.eq_true_of_ne_false removal, convert fixes; CommonBases custom tactics control/cc/ec expanded to repeat-first blocks and file split for 1MiB cap).

import Definitions.hex_e1.hex_44.Def_COAICombinatoricsContingencyTablesTransportIntegerTruncatedTransport

namespace OAI

/-! # The zero-extended energy is the actual box-restricted graph energy -/

namespace ContingencyTables.IntegerWeightedTransport

open scoped BigOperators Classical
open IntegerBoxTruncation BalancedBox

variable {C : Type*} [Fintype C] [DecidableEq C]

theorem graphEnergy_truncate (V : Finset (C → ℕ)) (f H : (C → ℕ) → ℝ)
    (m : C → ℕ) (R : ℕ) (hf : ∀ x, 0 ≤ f x) :
    integerGraphEnergy V (truncate f m R) H=
      integerGraphEnergy (V.filter (fun x => InBox m x ∧ (∑ i, x i)=R)) f H := by
  unfold integerGraphEnergy
  rw [←Finset.filter_product,Finset.filter_filter]
  simp only [Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  by_cases ha : IntegerExchangeAdjacent e.1 e.2
  · by_cases hx : InBox m e.1 ∧ (∑ i, e.1 i)=R
    · by_cases hy : InBox m e.2 ∧ (∑ i, e.2 i)=R
      · simp only [ha,hx,hy,↓reduceIte,and_self,edgeTerm,truncate]
      · simp [ha,hx,hy,edgeTerm,truncate,min_eq_right (hf e.1)]
    · by_cases hy : InBox m e.2 ∧ (∑ i, e.2 i)=R
      · simp [ha,hx,hy,edgeTerm,truncate,min_eq_left (hf e.2)]
      · simp [ha,hx,hy,edgeTerm,truncate]
  · simp only [ha,and_false,↓reduceIte]

end ContingencyTables.IntegerWeightedTransport

end OAI


