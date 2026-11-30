-- Prove2me | Definitions.hex_99.hex_d4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ThetaAtRootAlt
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ThetaAtRootAlt
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T10:32:09.146576+00:00
-- url     : https://prove2.me/theorems/99d45dc1-fd91-45a8-9857-cbc7a73a7dd2
-- title:
--   Theta At Root Alt
-- statement:
--   Definitions and structural lemmas for Theta At Root Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ThetaAtRootAlt.lean

import Mathlib
import Definitions.hex_e6.hex_1d.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsGLLatBasisOfIsSplitEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.LTB
open PowerSeries
section Roots
variable {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O]
end Roots
section Main
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
def Fs (l : ℕ) (x₀ : O) (a : O⟦X⟧) : O⟦X⟧ :=
  ∑ i ∈ Finset.range l, (1 + a) ^ i * (1 + C x₀) ^ (l - 1 - i)
end Main
end Formalism.MainNotions.N.FrobeniusPowerSeries.LTB


