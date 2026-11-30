-- Prove2me | Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T10:59:25.293291+00:00
-- url     : https://prove2.me/theorems/27eacfa2-5308-4b07-b05c-eeba5a59dfec
-- title:
--   Dvd Of Coeff Subst XPow Ne Zero
-- statement:
--   Definitions and structural lemmas for Dvd Of Coeff Subst XPow Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/DvdOfCoeffSubstXPowNeZero.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace DualFramesAlt.EigenUniformiser
open PowerSeries
variable {O : Type*} [CommRing O]
section Coordinate
variable {p : PowerSeries O} (hp0 : constantCoeff p = 0) (hp1 : IsUnit (coeff 1 p))
include hp0 hp1
end Coordinate
end DualFramesAlt.EigenUniformiser


