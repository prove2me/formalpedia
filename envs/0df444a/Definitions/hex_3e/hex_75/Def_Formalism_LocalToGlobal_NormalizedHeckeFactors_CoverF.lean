-- Prove2me | Definitions.hex_3e.hex_75.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverF
-- name    : Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverF
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:22:36.259043+00:00
-- url     : https://prove2.me/theorems/3e75ffcd-eea7-5b7c-9577-cdd90ccd6b46
-- title:
--   Cover F
-- statement:
--   Definitions and structural lemmas for Cover F, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverF.lean

import Definitions.hex_36.hex_6c.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverThm
import Definitions.hex_37.hex_a9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ThetaScalarFamilyOfEigenvalue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
namespace Formalism.L2
def LocsCoverTwF {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, Formalism.MainNotions.N.LocsCoverTw (Fm.D x i)
end Formalism.L2


