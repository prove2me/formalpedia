-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.kap0A_nonneg_of_hiFacts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:34:57.703121+00:00
-- url     : https://prove2.me/submissions/568288a4-8874-43d2-8348-169162458247

import Definitions.hex_e1.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockBoundUniformiser
import Definitions.hex_3a.hex_33.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_KappaZeroNonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (hF : HIFacts C0 X) : 0 ≤ kappaZeroExponent X.p X.L.a X.Nt X.r := by
  unfold kappaZeroExponent
  have h : 0 ≤ Real.logb (X.p : ℝ) (X.L.a : ℝ) :=
    div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
  exact mul_nonneg (by positivity) h
end Formalism.MainNotions.G.SymmetricFormBlocks
