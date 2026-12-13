-- Prove2me | Definitions.hex_e9.hex_6b.Def_COAICombinatoricsContingencyTablesSamplingPhysicalPaperCapacity
-- name    : COAICombinatoricsContingencyTablesSamplingPhysicalPaperCapacity
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T05:33:58.865908+00:00
-- url     : https://prove2.me/theorems/e96bad3e-3abd-58d2-abbf-753d587e48ab
-- title:
--   Contingency COAICombinatoricsContingencyTablesSamplingPhysicalPaperCapacity
-- statement:
--   Part of the contingency-table chain construction (energy comparisons and the 152*d^5 inverse-gap bound for the ideal auxiliary chain, d=10+(m+1)(n+1), U=2, L=100d^2), mvp593/math contingency-tables retargeted to Lean v4.33.1.
-- source:
--   mvp593/math contingency-tables/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames, Bool.eq_true_of_ne_false removal, convert fixes; CommonBases custom tactics control/cc/ec expanded to repeat-first blocks and file split for 1MiB cap).

import Definitions.hex_bd.hex_06.Def_COAICombinatoricsContingencyTablesSamplingPhysicalResidualMargins

namespace OAI

/-! # The manuscript capacity bounds every physical residual completion -/

namespace ContingencyTables.SmallGraphProfiles

open scoped BigOperators Classical
open PhysicalCompletionFibres FirstPaperProfiles FirstPaperPhysicalMarginal CompletionCounts

universe u
variable {I J : Type u} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

lemma physical_paper_capacity (small : I → J → Bool) (r : I → ℕ) (c : J → ℕ)
    (d L U : ℕ) (hd : Fintype.card I*Fintype.card J ≤ d)
    (z : PhysicalStates small (paperCapacity small r d L U) r c L) :
    ∀ i j,small i j=false →
      (∑ k,residualRows small (paperCapacity small r d L U) r c L z k) ≤
        paperCapacity small r d L U i j :=
  paper_capacity_excludes_none small
    (smallView small (physicalProfile small (paperCapacity small r d L U) r c L z) false)
    r d L U hd

end ContingencyTables.SmallGraphProfiles

end OAI


