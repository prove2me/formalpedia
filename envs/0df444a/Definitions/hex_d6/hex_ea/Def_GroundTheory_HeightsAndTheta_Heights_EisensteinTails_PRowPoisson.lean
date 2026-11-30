-- Prove2me | Definitions.hex_d6.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_EisensteinTails_PRowPoisson
-- name    : GroundTheory_HeightsAndTheta_Heights_EisensteinTails_PRowPoisson
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:01:56.058081+00:00
-- url     : https://prove2.me/theorems/d6ea19f0-0420-492c-9bb0-baf9e6f1909c
-- title:
--   PRow Poisson
-- statement:
--   Definitions and structural lemmas for PRow Poisson, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EisensteinTails/PRowPoisson.lean

import Mathlib
import Definitions.hex_53.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_EisensteinTails_Statements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.LeavesOrthogonalSum
open Complex MeasureTheory Filter Asymptotics
open scoped Real FourierTransform
noncomputable section
namespace RowPoisson
def pw (Y : ℝ) (a : ℂ) (t : ℝ) : ℂ :=
  ((t ^ 2 + Y ^ 2 : ℝ) : ℂ) ^ (-a)
end RowPoisson
end
end GroundTheory.Heights₂.Heights.LeavesOrthogonalSum


