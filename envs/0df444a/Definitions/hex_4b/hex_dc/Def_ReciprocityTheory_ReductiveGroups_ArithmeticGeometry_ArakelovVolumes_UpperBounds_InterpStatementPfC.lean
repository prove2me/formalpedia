-- Prove2me | Definitions.hex_4b.hex_dc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfC
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfC
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:11:54.681389+00:00
-- url     : https://prove2.me/theorems/4bdcbd2e-47da-5d59-892b-55a31e313d47
-- title:
--   Interp Statement Pf C
-- statement:
--   Definitions and structural lemmas for Interp Statement Pf C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/InterpStatementPfC.lean

import Definitions.hex_ac.hex_e0.Def_ReciprocityTheory_L2DbarEstimates_NormFibrations_Hormander
import Definitions.hex_05.hex_52.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_ChartSymmEventuallyEq
import Definitions.hex_c1.hex_a3.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_EventuallyDifferentiableAtOfContDiffAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.HE
open ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal
noncomputable section
variable {n : ℕ} {U : Set (V n)}
def ext0 (F : U → ℂ) (y : V n) : ℂ := by
  classical
  exact if h : y ∈ U then F ⟨y, h⟩ else 0
end
end ReciprocityTheory.ChartRestriction.G.AR.Up.HE


