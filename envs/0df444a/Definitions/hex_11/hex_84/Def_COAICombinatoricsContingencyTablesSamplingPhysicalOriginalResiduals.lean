-- Prove2me | Definitions.hex_11.hex_84.Def_COAICombinatoricsContingencyTablesSamplingPhysicalOriginalResiduals
-- name    : COAICombinatoricsContingencyTablesSamplingPhysicalOriginalResiduals
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T05:10:17.350964+00:00
-- url     : https://prove2.me/theorems/1184aff3-0918-55ba-9b44-3738cf5b3e9a
-- title:
--   Contingency COAICombinatoricsContingencyTablesSamplingPhysicalOriginalResiduals
-- statement:
--   Part of the contingency-table chain construction (energy comparisons and the 152*d^5 inverse-gap bound for the ideal auxiliary chain, d=10+(m+1)(n+1), U=2, L=100d^2), mvp593/math contingency-tables retargeted to Lean v4.33.1.
-- source:
--   mvp593/math contingency-tables/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames, Bool.eq_true_of_ne_false removal, convert fixes; CommonBases custom tactics control/cc/ec expanded to repeat-first blocks and file split for 1MiB cap).

import Definitions.hex_bd.hex_06.Def_COAICombinatoricsContingencyTablesSamplingPhysicalResidualMargins

namespace OAI

/-! # Positive completion weight enforces the original residual tests -/

namespace ContingencyTables.SmallGraphProfiles

open scoped BigOperators Classical
open PhysicalCompletionFibres FirstPaperProfiles FirstPaperPhysicalMarginal
open CompletionCounts PaddedCompletions SmallContextFibres

universe u
variable {I J : Type u} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

lemma physical_original_residuals (small : I → J → Bool) (B : I → J → ℕ)
    (r : I → ℕ) (c : J → ℕ) (L : ℕ)
    (z : PhysicalStates small B r c L)
    (hcap : ∀ i j,small i j=false → (∑ k,residualRows small B r c L z k) ≤ B i j) :
    OriginalResidualsNonnegative small B
      (smallView small (physicalProfile small B r c L z) false)
      (smallView small (physicalProfile small B r c L z) true) r c := by
  have hh := hardMarginal_eq_completionCount small B r c L
    (physicalProfile small B r c L z) (naturalProfile_bounded z.val.val) hcap
  by_contra hn
  rw [if_neg hn] at hh
  have hp := z.property
  change 0 < hardMarginal small B r c L (physicalProfile small B r c L z) at hp
  rw [hh] at hp
  exact lt_irrefl _ hp

end ContingencyTables.SmallGraphProfiles

end OAI


