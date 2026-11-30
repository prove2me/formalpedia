-- Prove2me | Definitions.hex_39.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_P2PowMemSpanCUniformizerPowP1PowMulXPow
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_P2PowMemSpanCUniformizerPowP1PowMulXPow
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:59:19.984998+00:00
-- url     : https://prove2.me/theorems/3901ae0c-0a9f-5867-8f9c-d2c141bb8f3a
-- title:
--   P2 Pow Mem Span CUniformizer Pow P1 Pow Mul XPow
-- statement:
--   Definitions and structural lemmas for P2 Pow Mem Span CUniformizer Pow P1 Pow Mul XPow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/P2PowMemSpanCUniformizerPowP1PowMulXPow.lean

import Definitions.hex_da.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_FormalSeriesValueAtTwoPointsGenericPoints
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
namespace ContPA
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
section P2
variable {l : ℕ} [hlp : Fact l.Prime] {p1 p2 e u α β : O⟦X⟧}
variable {ϖ : O} (hϖ : Irreducible ϖ)
include hϖ
end P2
end ContPA
end Formalism.MainNotions.N.FrobeniusPowerSeries


