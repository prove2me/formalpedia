-- Prove2me | Definitions.hex_8e.hex_37.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ThresholdFinalFacts
-- name    : Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ThresholdFinalFacts
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:05:39.821563+00:00
-- url     : https://prove2.me/theorems/8e379d51-fa93-5896-bfe4-9b7a6fcd079a
-- title:
--   Threshold Final Facts
-- statement:
--   Definitions and structural lemmas for Threshold Final Facts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/ThresholdFinalFacts.lean

import Definitions.hex_b5.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_NumBase
import Definitions.hex_da.hex_75.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ColumnSpanNumericalFacts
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
structure WinFacts (K : Cst) (X : Dat) : Prop where
  arnn : 0 ≤ X.ar
  uann : 0 ≤ X.ar + X.ar / (X.k * X.Y)
  blge : X.b' / 2 ≤ X.bl
  bule : X.bu ≤ 3 * X.b' / 2
  bunn : 0 ≤ X.bu
  wa_ge : X.Yb * X.N * LaI K.C₀ X.N₁ X.ar * X.b' - 1 ≤ ((X.Wa 0).card : ℝ)
  wb_ge : X.Yb * X.N * LaI K.C₀ X.N₁ X.ar * X.b' / X.k - 1 ≤ ((X.Wb 0).card : ℝ)
end Formalism.MainNotions.flipOneThree.Pf
end


