-- Prove2me | Definitions.hex_c4.hex_42.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_FourierIntegralBound
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_FourierIntegralBound
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T23:36:19.447384+00:00
-- url     : https://prove2.me/theorems/c442618b-3339-5975-aa21-98435726003b
-- title:
--   Fourier Integral Bound
-- statement:
--   Definitions and structural lemmas for Fourier Integral Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/FourierIntegralBound.lean

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_3e.hex_7c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FirstStatementC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
namespace PositivityTheory.jumpWindows
namespace FourierIntegralBound
open Real
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
def sc (β : V →L[ℝ] V →L[ℝ] ℝ) : V →L[ℝ] V →L[ℝ] ℝ := (2 * π)⁻¹ • β
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
end FourierIntegralBound
end PositivityTheory.jumpWindows
end


