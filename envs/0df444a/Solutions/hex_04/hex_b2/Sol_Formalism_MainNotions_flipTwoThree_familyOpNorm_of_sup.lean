-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.familyOpNorm_of_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:24:35.685316+00:00
-- url     : https://prove2.me/submissions/f312216e-4554-4860-b94f-3cb48cb63124

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_95.hex_a4.Thm_Formalism_MainNotions_flipTwoThree_familyOpNorm_of_sup_jet
import Theorems.hex_72.hex_b5.Thm_Formalism_MainNotions_flipTwoThree_jetInt_holds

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
open Formalism.BasicNotions
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (hS : FamilySupremumBound Fm) (h2 : admF2 Fm) (h1 : ConclusionF1 Fm) : ConclusionF2 Fm := by
  exact familyOpNorm_of_sup_jet Fm hS (fun x i => jetInt_holds _) h2 h1
end Formalism.MainNotions.flipTwoThree
