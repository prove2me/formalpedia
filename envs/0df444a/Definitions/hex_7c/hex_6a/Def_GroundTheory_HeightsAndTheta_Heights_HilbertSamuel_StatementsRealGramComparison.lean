-- Prove2me | Definitions.hex_7c.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRealGramComparison
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRealGramComparison
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T11:47:59.623923+00:00
-- url     : https://prove2.me/theorems/7c6ae787-9115-5b76-a3a8-895a793c79bb
-- title:
--   Statements Real Gram Comparison
-- statement:
--   Definitions and structural lemmas for Statements Real Gram Comparison, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsRealGramComparison.lean

import Mathlib
import Definitions.hex_68.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResolutionMetricObjects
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Asymptotics
noncomputable section
def RealGramComparison.Statement : Prop :=
  ∀ (D : ℕ) (Ω : Type) [Field Ω] [CharZero Ω] (κ : Type) [Fintype κ] (d : HSMDatum D Ω κ)
    (e : Fin (D + 1) → Ix κ), IsProjFrame d.x e →
    (fun n => resChi d n - resCChi d n) =O[atTop] fun n : ℕ => (n : ℝ) ^ D * Real.log ((n : ℝ) + 1)
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


