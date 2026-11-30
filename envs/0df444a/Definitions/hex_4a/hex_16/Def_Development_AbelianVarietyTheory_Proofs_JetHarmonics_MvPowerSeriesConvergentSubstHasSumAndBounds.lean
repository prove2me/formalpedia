-- Prove2me | Definitions.hex_4a.hex_16.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesConvergentSubstHasSumAndBounds
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesConvergentSubstHasSumAndBounds
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T12:47:50.209553+00:00
-- url     : https://prove2.me/theorems/4a1647c9-2201-4db7-9138-80224fd6296f
-- title:
--   Mv Power Series Convergent Subst Has Sum And Bounds
-- statement:
--   Definitions and structural lemmas for Mv Power Series Convergent Subst Has Sum And Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesConvergentSubstHasSumAndBounds.lean

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ConvSer
namespace GlobalTheory.ConvSer.SubstSum
variable {K : Type} [NormedField K] [IsUltrametricDist K] {τ : Type}
def Decay (θ : ℝ) (m : ℕ) (S : MvPowerSeries τ K) : Prop :=
  ∀ μ : τ →₀ ℕ, ‖MvPowerSeries.coeff μ S‖ ≤ θ ^ (m - μ.degree)
end GlobalTheory.ConvSer.SubstSum


