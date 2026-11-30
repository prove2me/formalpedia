-- Prove2me | Definitions.hex_5e.hex_ad.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_MassLev2
-- name    : Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_MassLev2
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T11:47:04.750068+00:00
-- url     : https://prove2.me/theorems/5ead5ebf-fda2-53ee-ab5a-f2cdd1f5a779
-- title:
--   Mass Lev2
-- statement:
--   Definitions and structural lemmas for Mass Lev2, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/TubeMeasures/DisjointTubes/MassLev2.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
namespace MainStatements.Tam
def massB (E : Type) [Field E] [NumberField E] (r : ℕ) : ℝ :=
  (3 * ((Module.finrank ℚ E : ℝ) ^ 2 * (r : ℝ) ^ 4 *
    (|(discr E : ℝ)| ^ ((1 : ℝ) / (Module.finrank ℚ E : ℝ))) ^ 2)) ^ (3 * Module.finrank ℚ E * r ^ 2)
def massLev2 (E : Type) [Field E] [NumberField E] (r M : ℕ) : ℝ :=
  (M : ℝ) ^ (Module.finrank ℚ E * r ^ 2) * 15 ^ (Module.finrank ℚ E * r ^ 2) * massB E r
end MainStatements.Tam
end


