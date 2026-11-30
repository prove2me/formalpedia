-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.chi_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:19:57.983115+00:00
-- url     : https://prove2.me/submissions/05534e18-5cca-48dd-88ab-89a2b747d53f

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_df.hex_2d.Thm_Formalism_MainNotions_flipTwoThree_continuous_circleChar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open MeasureTheory Complex
variable {ι : Type} [Fintype ι]
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (e : ι →₀ ℕ) : Continuous (chi e) := by
  unfold chi
  exact continuous_finset_prod _ fun g _ => (continuous_circleChar _).comp (continuous_apply g)
end Formalism.MainNotions.flipTwoThree
