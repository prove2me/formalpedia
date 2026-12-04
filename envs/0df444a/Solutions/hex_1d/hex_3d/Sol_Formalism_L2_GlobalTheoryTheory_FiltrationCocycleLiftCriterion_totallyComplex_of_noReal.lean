-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion.totallyComplex_of_noReal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:22:04.212658+00:00
-- url     : https://prove2.me/submissions/d3de617a-4208-4745-bcbe-86e00ccaa99f

import Definitions.hex_ad.hex_83.Def_Formalism_LocalToGlobal_GlobalTheory_GL2_Statement
import Definitions.hex_d0.hex_5f.Def_Formalism_SharpRestriction_GlobalSchurBounds_FirstClaimLemmaTwoFourOfLemmaTwoThree
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_cb.hex_38.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Principal
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_bc.hex_b5.Def_Formalism_UnipotentAdelicQuotients_ClassNumberQuad
import Definitions.hex_37.hex_c4.Def_Formalism_LocalToGlobal_GlobalTheory_GL2_TotallyComplexOfNoReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ShortIntervalPrimes NumberField
variable {K0 : Type} [Field K0] [NumberField K0]
namespace Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion
theorem _root_.solution (hE : IsEmpty (K0 →+* ℝ)) : IsTotallyComplex K0 :=
  ⟨fun v => InfinitePlace.not_isReal_iff_isComplex.1 fun hv => by
    have := hE
    exact isEmptyElim (InfinitePlace.embedding_of_isReal hv)⟩
end Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion
