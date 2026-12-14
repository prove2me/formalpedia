-- Prove2me | Definitions.hex_44.hex_fa.Def_DynApproxIdx_Main_GrowthBudget18
-- name    : DynApproxIdx_Main_GrowthBudget18
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T14:53:09.498743+00:00
-- url     : https://prove2.me/theorems/44fa65ea-865f-5c2e-872a-0a5bcb29986e
-- title:
--   Counting constant at the corrected clock exponent ($K = \max(C_0, 10^{24})$, $e = 4$)
-- statement:
--   The counting constant, cell allowance and allocation expression of the fixed-scale dynamic approximate text index at the corrected clock exponent.  `baseK18 = 10^24`, `countingK18 C₀ = max C₀ 10^24`; `growthBudget18` and `allocation18` are the published `growthBudget17`/`allocation17` (no budget constant occurs in a cell count), with the defining equalities.  The constant is raised because the published directory-walk charge cannot be funded at `K = 10^16` for any exponent: at `s = 2` a restricted sequence forces `k = 1` and `L = 1`, so an edit's clock is `2K` while one edit's directory walk already costs $1.4787\cdot10^{22}$ steps; at `e = 4`, `K = 10^{24}` funds it uniformly in `s`.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, Sections 3.2 and 8-9, Appendix B (native construction); the counting constant is corrected by the machine-checked clock audit of the published directory charge.

import Definitions.hex_5a.hex_c5.Def_DynApproxIdx_Main_GrowthBudget17

/-!
The cell allowance and uniform counting constant at the corrected clock exponent.

Wave-21's clock audit (`ClockAudit21`, `Envelope21`) shows that the published
directory charge cannot be funded at `K = 10^16` for any exponent: at `s = 2`
the restricted sequence forces `k = 1` and `L = logb 2 2 = 1`, so the edit
clock `K * (F + q) * L^e` is `2K` whatever `e` is, while one edit already costs
at least `dirFuel 96 = 1.4787e22` steps.  The exponent only enters through
`L^e`, so the fix is a larger constant, not a larger exponent alone:
`K = max C₀ 10^24` with `e = 4` is funded uniformly in `s` (`funded_at_K24`),
with a factor-four margin.

`K` occurs in `Realizes` only as an upper bound on `time` and on `space` and in
the three lower-bound conjuncts of `ScaleArithmetic`, so raising it weakens
every requirement.  `growthBudget17` and `allocation17` do not mention `K` at
all (they are cell counts, not budgets), so the 18 versions are the same
functions; the equalities below are definitional.

Definitions only.
-/

namespace DynApproxIdx.Main

open DynBrooks
open FixedScaleController (arenaSize levels)
open NativeFallbackImage (growth)
open Wave12Counting (windowBound initialCells)

namespace Wave17Counting

/-- `10^24`: the counting constant at which the published directory charge is
funded at every scale at exponent four. -/
noncomputable def baseK18 : ℝ := 1000000000000000000000000

/-- The counting constant at the corrected exponent: `max C₀ 10^24`. -/
noncomputable def countingK18 (C₀ : ℕ) : ℝ := max (C₀ : ℝ) baseK18

/-- Raw edit growth, relay storage and emitted footprint at the 18 definitions.
This is `growthBudget17`; no `K` occurs in it. -/
def growthBudget18 (nlevels power k s : ℕ) (σ : List Op) : ℕ :=
  growth (arenaSize nlevels power s) (windowBound k σ) +
    CountingAudit.hierarchyRelayAllowance (levels nlevels s) +
    emittedFootprint (levels nlevels s)

/-- The D01/D02 allocation expression at the 18 definitions.  This is
`allocation17`; no `K` occurs in it. -/
def allocation18 (nlevels power k s : ℕ) (σ : List Op) : ℕ :=
  initialCells nlevels s + σ.length * growthBudget18 nlevels power k s σ +
    2 * windowBound k σ + 777

lemma baseK18_pos : 0 < baseK18 := by norm_num [baseK18]

lemma baseK17_le_baseK18 : baseK17 ≤ baseK18 := by norm_num [baseK17, baseK18]

lemma C₀_le_countingK18 (C₀ : ℕ) : (C₀ : ℝ) ≤ countingK18 C₀ := le_max_left _ _

lemma countingK18_pos (C₀ : ℕ) : 0 < countingK18 C₀ :=
  baseK18_pos.trans_le (le_max_right _ _)

lemma baseK17_le_countingK18 (C₀ : ℕ) : baseK17 ≤ countingK18 C₀ :=
  baseK17_le_baseK18.trans (le_max_right _ _)

lemma countingK17_le_countingK18 (C₀ : ℕ) : countingK17 C₀ ≤ countingK18 C₀ := by
  unfold countingK17 countingK18
  exact max_le_max_left _ baseK17_le_baseK18

lemma growthBudget18_eq (nlevels power k s : ℕ) (σ : List Op) :
    growthBudget18 nlevels power k s σ = growthBudget17 nlevels power k s σ := rfl

lemma allocation18_eq (nlevels power k s : ℕ) (σ : List Op) :
    allocation18 nlevels power k s σ = allocation17 nlevels power k s σ := rfl

end Wave17Counting

end DynApproxIdx.Main


