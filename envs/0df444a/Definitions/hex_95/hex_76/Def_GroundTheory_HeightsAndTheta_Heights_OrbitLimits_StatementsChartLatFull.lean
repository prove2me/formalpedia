-- Prove2me | Definitions.hex_95.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsChartLatFull
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsChartLatFull
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T11:47:06.940637+00:00
-- url     : https://prove2.me/theorems/9576bdcf-0578-52ee-84af-0141c5382c63
-- title:
--   Statements Chart Lat Full
-- statement:
--   Definitions and structural lemmas for Statements Chart Lat Full, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StatementsChartLatFull.lean

import Mathlib
import Definitions.hex_ce.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveBoxCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
def ChartLatFull.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [NumberField Ω]
    (y : (Σ k, ι k) → Ω), Birational y →
    ∀ (a : K → ℤ) (τ : ℕ) (s : Ω), ∃ n : ℕ, 0 < n ∧ (n : Ω) * s ∈ chartLat y a τ
end GroundTheory.Heights₂.Heights.Targets


