-- Prove2me | Definitions.hex_96.hex_3f.Def_Formalism_PeriodIntegrals_AdUnimod
-- name    : Formalism_PeriodIntegrals_AdUnimod
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-24T12:24:23.097515+00:00
-- url     : https://prove2.me/theorems/963f116a-3acf-4cf8-b187-ec25dbf0d428
-- title:
--   Ad Unimod
-- statement:
--   Definitions and structural lemmas for Ad Unimod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/AdUnimod.lean

import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
namespace PI
def AdUnimod : Prop :=
  ∀ (I : Formalism.MainNotions.S.AutInst) (μf : Measure I.Gf), μf.IsHaarMeasure → μf.IsMulRightInvariant
end PI
end


