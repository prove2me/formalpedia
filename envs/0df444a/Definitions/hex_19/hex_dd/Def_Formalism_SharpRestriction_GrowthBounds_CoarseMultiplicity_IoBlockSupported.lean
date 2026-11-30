-- Prove2me | Definitions.hex_19.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_IoBlockSupported
-- name    : Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_IoBlockSupported
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:55:37.495796+00:00
-- url     : https://prove2.me/theorems/19ddf7f9-2e98-5d63-9401-94170f93b9a8
-- title:
--   Io Block Supported
-- statement:
--   Definitions and structural lemmas for Io Block Supported, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/IoBlockSupported.lean

import Definitions.hex_ef.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FtFockZeroLeft
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
section Gen
variable {K : Type} [Field K] {σ : Type}
end Gen
def segVars (X : Loc) (j : Fin (numSeg X.TT)) : Set ((X.TT × Bool) × Fin (X.m + 1)) :=
  {v | v.1.1 = topEnd X j ∨ ∃ i, v.1.1 = topOdd X j i}
end Formalism.MainNotions.ColumnSystems.Pf


