-- Prove2me | Definitions.hex_52.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_InterlacingWalks_GlueSt
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_InterlacingWalks_GlueSt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:31:48.028394+00:00
-- url     : https://prove2.me/theorems/522581c2-be7c-5a15-9e65-3154614aab26
-- title:
--   Glue St
-- statement:
--   Definitions and structural lemmas for Glue St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/InterlacingWalks/GlueSt.lean

import Definitions.hex_7c.hex_01.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_InterlacingWalks_LowerStepStatement
import Definitions.hex_5c.hex_69.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_StepDownStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
def WalkStepStatement : Prop :=
  S0.IntSStatement → StepStatement →
    ∀ (k r : ℕ) (u : Fin k → ℝ) (v : Fin (k - 1) → ℝ) (b : Fin (2 * r + 2) → ℝ) (h : ℝ) (t : ℕ),
      1 ≤ k → IsHCPar (parLam k r v b) → Interlaces k r u v b → HalfInts k r u v b → LowGaps r b h →
      StepGap (parEps k r) r h → BesselNZ (parEps k r) (lamT k r u b t) u →
      BesselNZ (parEps k r) (parLam k r v b) u
end ReciprocityTheory.ChartRestriction.DS.Lap


