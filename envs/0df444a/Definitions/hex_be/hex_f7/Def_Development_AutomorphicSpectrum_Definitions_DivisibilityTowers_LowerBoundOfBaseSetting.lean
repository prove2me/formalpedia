-- Prove2me | Definitions.hex_be.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LowerBoundOfBaseSetting
-- name    : Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LowerBoundOfBaseSetting
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T13:26:36.81736+00:00
-- url     : https://prove2.me/theorems/bef766eb-ee10-595d-8421-028e13d6483d
-- title:
--   Lower Bound Of Base Setting
-- statement:
--   Definitions and structural lemmas for Lower Bound Of Base Setting, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/DivisibilityTowers/LowerBoundOfBaseSetting.lean

import Mathlib
import Definitions.hex_a1.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HasBaseDegreeSetting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
namespace GlobalTheory.CompanionTheory.Ar.Top.HhModel
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
end GlobalTheory.CompanionTheory.Ar.Top.HhModel


