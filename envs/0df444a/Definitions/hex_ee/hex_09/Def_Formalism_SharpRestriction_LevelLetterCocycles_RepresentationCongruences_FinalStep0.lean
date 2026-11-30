-- Prove2me | Definitions.hex_ee.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_FinalStep0
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_FinalStep0
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:05:06.451613+00:00
-- url     : https://prove2.me/theorems/ee098103-6940-4814-b29c-4ca3a033ecbd
-- title:
--   Final Step0
-- statement:
--   Definitions and structural lemmas for Final Step0, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/FinalStep0.lean

import Mathlib
import Definitions.hex_ef.hex_6b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_TsumThree
import Definitions.hex_0d.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsSumPadicValIntWindowEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
def bandBound (l h w S η : ℕ) (band : ℝ) : ℝ :=
  (h : ℝ) / (l : ℝ) ^ 2 + ((w : ℝ) + η) / l + S + 1 + Real.logb l (2 * (h : ℝ)) + η * band
def brOne (l h w S η R : ℕ) (band : ℝ) : ℝ :=
  (h : ℝ) / (l : ℝ) ^ 2 + ((w : ℝ) + η) / l + (R : ℝ) ^ 2 * (S + 1 + Real.logb l (2 * (h : ℝ))) +
    η * band
end Formalism.MainNotions.N.FrobeniusPowerSeries


