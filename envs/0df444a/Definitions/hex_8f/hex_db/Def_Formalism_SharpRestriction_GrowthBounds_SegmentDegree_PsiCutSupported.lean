-- Prove2me | Definitions.hex_8f.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_PsiCutSupported
-- name    : Formalism_SharpRestriction_GrowthBounds_SegmentDegree_PsiCutSupported
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:52:12.420057+00:00
-- url     : https://prove2.me/theorems/8fdb4697-9cf0-52c7-9798-a222bfa92019
-- title:
--   Psi Cut Supported
-- statement:
--   Definitions and structural lemmas for Psi Cut Supported, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/PsiCutSupported.lean

import Definitions.hex_5c.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_KillOfEmpty
import Definitions.hex_29.hex_6f.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NegDminusLeMu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
section Dict
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) {L₁ N₁ : ℕ}
end Dict
section Supp
variable {R : Type} [CommRing R] {N r : ℕ}
end Supp
end Formalism.MainNotions.SelectionLemmas.Pf


