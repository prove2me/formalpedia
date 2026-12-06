-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.DCalcDH.sqN_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:09:35.516602+00:00
-- url     : https://prove2.me/submissions/745b3e68-e42d-410a-8779-dac557b22818

import Definitions.hex_ca.hex_81.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DCalcC
import Definitions.hex_b3.hex_93.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_PowMulExpLeHalfExp
import Definitions.hex_3c.hex_1d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DCalcD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
open PositivityTheory.Rg.Sw.Glob.DCalcDH
open DCalcH DCalcBH
variable {m n : ℕ}
namespace PositivityTheory.Rg.Sw.Glob.DCalcDH
theorem _root_.solution (v : Fin m → Fin n → ℂ) : 0 ≤ sqN v := by
  unfold sqN; positivity
end PositivityTheory.Rg.Sw.Glob.DCalcDH
