-- Prove2me | Definitions.hex_8d.hex_23.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulPsiGUp
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulPsiGUp
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:52:15.690899+00:00
-- url     : https://prove2.me/theorems/8d238de9-f3a6-5c4a-98da-a01464553f26
-- title:
--   Smul Psi GUp
-- statement:
--   Definitions and structural lemmas for Smul Psi GUp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/SmulPsiGUp.lean

import Definitions.hex_37.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulMemLatOf
import Definitions.hex_48.hex_29.Def_Formalism_SubspaceCounting_SubspaceCountingProofs_TypeIIDown
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
open Formalism.MainNotions.G
variable {W Qq F : Type} [CommRing W] [Field Qq] [Algebra W Qq] [Field F] [Algebra W F] {n : ℕ}
  [IsDomain W] [IsPrincipalIdealRing W] [IsFractionRing W Qq]
def gUp (p : ℕ) (g : Matrix (Fin n) (Fin n) Qq) : Matrix (Fin n) (Fin n) Qq := ((p : Qq))⁻¹ • g
end Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G
end Formalism.MainNotions.FormalGroupSystem.Pf


