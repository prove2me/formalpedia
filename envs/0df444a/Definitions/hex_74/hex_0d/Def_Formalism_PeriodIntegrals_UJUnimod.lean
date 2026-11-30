-- Prove2me | Definitions.hex_74.hex_0d.Def_Formalism_PeriodIntegrals_UJUnimod
-- name    : Formalism_PeriodIntegrals_UJUnimod
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-24T12:09:28.133032+00:00
-- url     : https://prove2.me/theorems/740d1aa1-d622-4aae-8704-b68a7b2d069a
-- title:
--   UJUnimod
-- statement:
--   Definitions and structural lemmas for UJUnimod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UJUnimod.lean

import Mathlib
import Definitions.hex_c7.hex_06.Def_Formalism_RealPlaceAnalysis_InstMeasurableSpaceUJ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace PI.UJUnimod
def UJRightInv : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool), (Formalism.REAL.muG ε).IsMulRightInvariant
end PI.UJUnimod


