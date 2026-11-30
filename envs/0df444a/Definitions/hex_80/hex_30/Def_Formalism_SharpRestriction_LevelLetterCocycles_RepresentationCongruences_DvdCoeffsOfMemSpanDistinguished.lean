-- Prove2me | Definitions.hex_80.hex_30.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DvdCoeffsOfMemSpanDistinguished
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DvdCoeffsOfMemSpanDistinguished
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T11:28:15.890371+00:00
-- url     : https://prove2.me/theorems/803040ac-4892-5272-b283-828657f60c84
-- title:
--   Dvd Coeffs Of Mem Span Distinguished
-- statement:
--   Definitions and structural lemmas for Dvd Coeffs Of Mem Span Distinguished, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/DvdCoeffsOfMemSpanDistinguished.lean

import Definitions.hex_ee.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_MemPairOfMemSingle
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Factorization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
section ContMAux
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
end ContMAux
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {ϖ : O} (hϖ : Irreducible ϖ)
include hϖ
end Formalism.MainNotions.N.FrobeniusPowerSeries


