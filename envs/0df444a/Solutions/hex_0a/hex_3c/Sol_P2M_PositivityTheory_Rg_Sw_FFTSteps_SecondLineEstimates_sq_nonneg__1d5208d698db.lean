-- Prove2me | solution 1 for P2M_PositivityTheory_Rg_Sw_FFTSteps_SecondLineEstimates_sq_nonneg__1d5208d698db
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:35:25.419197+00:00
-- url     : https://prove2.me/submissions/8c74f346-298d-4416-8af4-25cc97fa632d

import Definitions.hex_c4.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_AssemblyAlt
import Definitions.hex_9c.hex_62.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_OneAddPowMulExpLe
import Definitions.hex_c9.hex_3b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_SecLineA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.FFTSteps PositivityTheory.Rg.Sw.FFTSteps.SecondLineEstimates
variable {m n : ℕ}
namespace PositivityTheory.Rg.Sw.FFTSteps.SecondLineEstimates
theorem _root_.solution (x : Fin m → Fin n → ℂ) : 0 ≤ _root_.PositivityTheory.Rg.Sw.FFTSteps.SecondLineEstimates.sq x := by
  unfold sq; positivity
end PositivityTheory.Rg.Sw.FFTSteps.SecondLineEstimates
