-- Prove2me | Definitions.hex_31.hex_3e.Def_COAICombinatoricsContingencyTablesSamplingPhysicalExchangeMargins
-- name    : COAICombinatoricsContingencyTablesSamplingPhysicalExchangeMargins
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T05:11:19.745795+00:00
-- url     : https://prove2.me/theorems/313e0056-e868-56f6-9cec-d2a3d24572e2
-- title:
--   Contingency COAICombinatoricsContingencyTablesSamplingPhysicalExchangeMargins
-- statement:
--   Part of the contingency-table chain construction (energy comparisons and the 152*d^5 inverse-gap bound for the ideal auxiliary chain, d=10+(m+1)(n+1), U=2, L=100d^2), mvp593/math contingency-tables retargeted to Lean v4.33.1.
-- source:
--   mvp593/math contingency-tables/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames, Bool.eq_true_of_ne_false removal, convert fixes; CommonBases custom tactics control/cc/ec expanded to repeat-first blocks and file split for 1MiB cap).

import Definitions.hex_21.hex_25.Def_COAICombinatoricsContingencyTablesSamplingSmallCoordinateSums
import Definitions.hex_11.hex_84.Def_COAICombinatoricsContingencyTablesSamplingPhysicalOriginalResiduals

namespace OAI

/-! # Actual padded residual margins change by at most two on exchange edges -/

namespace ContingencyTables.SmallGraphProfiles

open scoped BigOperators Classical
open PhysicalCompletionFibres FirstPaperProfiles FirstPaperPhysicalMarginal
open CompletionCounts PaddedCompletions SmallContextFibres IntegerWeightedTransport

lemma nat_residual_difference (r P A B : ℕ) (hA : A ≤ r) (hB : B ≤ r) :
    |((r-A+P:ℕ):ℤ)-((r-B+P:ℕ):ℤ)|=|(A:ℤ)-B| := by
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_sub hA,Nat.cast_sub hB]
  have he : (r:ℤ)-A+P-((r:ℤ)-B+P) = -((A:ℤ)-B) := by ring
  rw [he,abs_neg]

universe u
variable {I J : Type u} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

lemma exchange_residual_margins (small : I → J → Bool) (B : I → J → ℕ)
    (r : I → ℕ) (c : J → ℕ) (L : ℕ)
    (x y : PhysicalStates small B r c L)
    (hxcap : ∀ i j,small i j=false → (∑ k,residualRows small B r c L x k) ≤ B i j)
    (hycap : ∀ i j,small i j=false → (∑ k,residualRows small B r c L y k) ≤ B i j)
    (hxy : IntegerExchangeAdjacent (physicalProfile small B r c L x) (physicalProfile small B r c L y)) :
    (∀ i,|(residualRows small B r c L y i:ℤ)-residualRows small B r c L x i| ≤ 2) ∧
    (∀ j,|(residualColumns small B r c L y j:ℤ)-residualColumns small B r c L x j| ≤ 2) := by
  have hx := physical_original_residuals small B r c L x hxcap
  have hy := physical_original_residuals small B r c L y hycap
  constructor
  · intro i
    unfold residualRows
    rw [nat_residual_difference _ _ _ _ (hy.1 i) (hx.1 i)]
    exact exchange_smallRow_abs small _ _ hxy i
  · intro j
    unfold residualColumns
    rw [nat_residual_difference _ _ _ _ (hy.2 j) (hx.2 j)]
    exact exchange_smallColumn_abs small B _ _ (naturalProfile_bounded x.val.val)
      (naturalProfile_bounded y.val.val) hxy j

end ContingencyTables.SmallGraphProfiles

end OAI


