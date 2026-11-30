-- Prove2me | Definitions.hex_27.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsMixedKleimanTop
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsMixedKleimanTop
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T12:01:38.737139+00:00
-- url     : https://prove2.me/theorems/27dffbb5-3db9-5331-be4c-b813513ff25a
-- title:
--   Statements Mixed Kleiman Top
-- statement:
--   Definitions and structural lemmas for Statements Mixed Kleiman Top, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsMixedKleimanTop.lean

import Mathlib
import Definitions.hex_b1.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsMixedKleimanLow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo
def MixedKleimanTop.Statement : Prop :=
  ∀ d : ℕ, 2 ≤ d → MixedKleiman.AtDim (d - 1) → MixedKleiman.LowAt d → MixedKleiman.TopAt d
end GroundTheory.Heights₂.Heights.HilbertSamuel


