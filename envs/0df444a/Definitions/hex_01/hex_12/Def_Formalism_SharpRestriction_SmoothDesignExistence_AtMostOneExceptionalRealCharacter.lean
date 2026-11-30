-- Prove2me | Definitions.hex_01.hex_12.Def_Formalism_SharpRestriction_SmoothDesignExistence_AtMostOneExceptionalRealCharacter
-- name    : Formalism_SharpRestriction_SmoothDesignExistence_AtMostOneExceptionalRealCharacter
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T16:20:57.458058+00:00
-- url     : https://prove2.me/theorems/01128800-6f98-44d4-94b8-21788df87f2c
-- title:
--   At Most One Exceptional Real Character
-- statement:
--   Definitions and structural lemmas for At Most One Exceptional Real Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/SmoothDesignExistence/AtMostOneExceptionalRealCharacter.lean

import Definitions.hex_6b.hex_1f.Def_Formalism_SharpRestriction_SmoothDesignExistence_ClosedLinkSOfClosedPeriodAndFiltration
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Mathlib
import Definitions.hex_b7.hex_9a.Def_Formalism_LandauZeroFreeBounds_NoZeroComplex
import Definitions.hex_d0.hex_5f.Def_Formalism_SharpRestriction_GlobalSchurBounds_FirstClaimLemmaTwoFourOfLemmaTwoThree
import Definitions.hex_84.hex_c9.Def_Formalism_SharpRestriction_GlobalSchurBounds_PropositionTwoFiveFamilyOfAdmitted
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_b4.hex_b3.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_ExplicitFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.Pk.SD
open Formalism.BasicNotions Formalism.MainNotions.S
structure RowsG {eps : ℝ} (Fm : FamP eps) : Prop where

  b5rec : ShortIntervalPrimes.FamilyPrimesAsPropTwoFive Fm
  b7rec : ShortIntervalPrimes.FamilyPrimesAsPropTwoSeven Fm

  familyRankBoundFourth : ShortIntervalPrimes.FamilyAdmittedLemmaFour Fm
  familyRankBoundEighth : ShortIntervalPrimes.FamilyTemperatureAsymptotic Fm
end Formalism.MainNotions.Pk.SD
end


