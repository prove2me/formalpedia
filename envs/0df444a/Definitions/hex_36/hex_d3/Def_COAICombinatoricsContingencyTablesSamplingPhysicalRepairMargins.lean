-- Prove2me | Definitions.hex_36.hex_d3.Def_COAICombinatoricsContingencyTablesSamplingPhysicalRepairMargins
-- name    : COAICombinatoricsContingencyTablesSamplingPhysicalRepairMargins
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T05:14:02.47802+00:00
-- url     : https://prove2.me/theorems/36d3a523-b3ae-5290-9b89-402f7d23fc6c
-- title:
--   Contingency COAICombinatoricsContingencyTablesSamplingPhysicalRepairMargins
-- statement:
--   Part of the contingency-table chain construction (energy comparisons and the 152*d^5 inverse-gap bound for the ideal auxiliary chain, d=10+(m+1)(n+1), U=2, L=100d^2), mvp593/math contingency-tables retargeted to Lean v4.33.1.
-- source:
--   mvp593/math contingency-tables/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames, Bool.eq_true_of_ne_false removal, convert fixes; CommonBases custom tactics control/cc/ec expanded to repeat-first blocks and file split for 1MiB cap).

import Definitions.hex_31.hex_3e.Def_COAICombinatoricsContingencyTablesSamplingPhysicalExchangeMargins
import Definitions.hex_8d.hex_f6.Def_COAICombinatoricsContingencyTablesSamplingRepairSmallMargins

namespace OAI

/-! # The physical padded residuals change by at most one on a repair -/

namespace ContingencyTables.SmallGraphProfiles

open scoped BigOperators Classical
open PhysicalCompletionFibres FirstPaperProfiles FirstPaperPhysicalMarginal
open CompletionCounts PaddedCompletions SmallContextFibres SmallContextCoordinates

universe u
variable {I J : Type u} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

lemma repair_residual_margins (small : I → J → Bool) (B : I → J → ℕ)
    (r : I → ℕ) (c : J → ℕ) (L : ℕ)
    (x y : PhysicalStates small B r c L)
    (hxcap : ∀ i j,small i j=false → (∑ k,residualRows small B r c L x k) ≤ B i j)
    (hycap : ∀ i j,small i j=false → (∑ k,residualRows small B r c L y k) ≤ B i j)
    (s t : I×J)
    (hd : IsDefect (smallView small (physicalProfile small B r c L x) false)
      (smallQ small B (physicalProfile small B r c L x)) s t)
    (ht : small t.1 t.2=true)
    (hcap : ∀ a : Cells small,repairMatrix
      (smallView small (physicalProfile small B r c L x) false) s t a.val.1 a.val.2 ≤ B a.val.1 a.val.2)
    (heq : physicalProfile small B r c L y=repairedProfile small B (physicalProfile small B r c L x) s t) :
    (∀ i,|(residualRows small B r c L y i:ℤ)-residualRows small B r c L x i| ≤ 1) ∧
    (∀ j,|(residualColumns small B r c L y j:ℤ)-residualColumns small B r c L x j| ≤ 1) := by
  have hx := physical_original_residuals small B r c L x hxcap
  have hy := physical_original_residuals small B r c L y hycap
  have hm := repair_small_margin_abs small B (physicalProfile small B r c L x) s t hd ht hcap
  constructor
  · intro i
    unfold residualRows
    rw [nat_residual_difference _ _ _ _ (hy.1 i) (hx.1 i),heq]
    exact hm.1 i
  · intro j
    unfold residualColumns
    rw [nat_residual_difference _ _ _ _ (hy.2 j) (hx.2 j),heq]
    exact hm.2 j

end ContingencyTables.SmallGraphProfiles

end OAI


