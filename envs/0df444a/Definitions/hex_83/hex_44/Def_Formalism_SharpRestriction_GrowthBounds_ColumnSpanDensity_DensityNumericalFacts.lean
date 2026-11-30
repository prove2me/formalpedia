-- Prove2me | Definitions.hex_83.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DensityNumericalFacts
-- name    : Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DensityNumericalFacts
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T09:48:49.809892+00:00
-- url     : https://prove2.me/theorems/8344dec6-7574-4953-9fa1-644917946123
-- title:
--   Density Numerical Facts
-- statement:
--   Definitions and structural lemmas for Density Numerical Facts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/DensityNumericalFacts.lean

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames
def P1 (m al be j : ℕ) : ℝ := (dimHar m al be : ℝ) / ((dimPol m (al + j) : ℝ) * dimPol m (be + j))
structure DensityNumericalFacts (K : Cst) (X : Dat) : Prop where
  m1 : 1 ≤ X.m
  cardP : 0 < (X.WaP K).card ∧ 0 < (X.WbP K).card
  dens : ∃ δ : ℝ, 0 ≤ δ ∧
    (∀ τ ≤ X.ccl, ∀ al ∈ X.Wa τ, ∀ be ∈ X.Wb τ, δ ≤ ∑ j ∈ Finset.range (X.Jn K + 1), P1 X.m al be j) ∧
    ((X.WaP K).card : ℝ) ^ X.N * ((X.WbP K).card : ℝ) ^ X.N ≤
      2 * δ ^ X.N * (((X.Wa 0).card : ℝ) ^ X.N * ((X.Wb 0).card : ℝ) ^ X.N)
end Formalism.MainNotions.flipOneThree.Pf
end


