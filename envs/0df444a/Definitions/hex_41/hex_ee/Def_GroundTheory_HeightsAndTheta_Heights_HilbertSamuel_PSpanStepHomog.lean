-- Prove2me | Definitions.hex_41.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSpanStepHomog
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSpanStepHomog
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:08:16.921618+00:00
-- url     : https://prove2.me/theorems/41ee62bb-d3f8-5597-9688-02a5db4e8ab3
-- title:
--   PSpan Step Homog
-- statement:
--   Definitions and structural lemmas for PSpan Step Homog, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSpanStepHomog.lean

import Mathlib
import Definitions.hex_e9.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSpanStepHomog
import Definitions.hex_76.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSpanStepLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
namespace SpanStepHomog
variable {K : Type} [Fintype K] {ι : K → Type} {Ω : Type} [Field Ω]
abbrev forms {q : ℕ} (w : Fin q → Ω) (e : ℕ) : AddSubgroup Ω :=
  gradedSpan w (fun _ : Fin 1 => 0) (fun _ => 1) e
end SpanStepHomog
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


