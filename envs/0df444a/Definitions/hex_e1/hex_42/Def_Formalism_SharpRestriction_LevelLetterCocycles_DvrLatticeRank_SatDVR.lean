-- Prove2me | Definitions.hex_e1.hex_42.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_SatDVR
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_SatDVR
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T10:59:59.22583+00:00
-- url     : https://prove2.me/theorems/e14291fb-c446-49b4-8c2d-bf5e8a9c40a0
-- title:
--   Sat DVR
-- statement:
--   Definitions and structural lemmas for Sat DVR, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/SatDVR.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace DualFramesAlt.SatDVR
noncomputable def toK (O K : Type*) [CommRing O] [Field K] [Algebra O K] (r : ℕ) :
    (Fin r → O) →ₗ[O] (Fin r → K) :=
  LinearMap.pi fun i => (Algebra.linearMap O K).comp (LinearMap.proj i)
section SlopeTestRemainingChoices
variable {O K : Type*} [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
  {r : ℕ}
variable [IsPrincipalIdealRing O]
end SlopeTestRemainingChoices
end DualFramesAlt.SatDVR


