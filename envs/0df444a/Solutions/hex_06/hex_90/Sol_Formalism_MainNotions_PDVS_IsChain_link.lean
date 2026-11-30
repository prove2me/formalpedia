-- Prove2me | solution 1 for Formalism.MainNotions.PDVS.IsChain.link
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:37:47.262629+00:00
-- url     : https://prove2.me/submissions/ab2dffe1-eb72-4b64-91b3-827bb10d4d97

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_80.hex_99.Def_Formalism_SharpRestriction_Divisibility_FunctionModelRallisFromInputs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PDVS
open Formalism.BasicNotions MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [instance] Loc2.gaGrp Loc2.msQ
open NumberField IsDedekindDomain
variable {D : D7} {X : ThetaX D}
namespace Formalism.MainNotions.PDVS
namespace IsChain
theorem _root_.solution {P : TH.TPar D} {μ : ℕ → X.Chr} : ∀ {j} {π}, IsChain X P μ j π → IsLink X P j π
  | 0, _, h => h
  | _ + 1, _, h => h.1
end IsChain
end Formalism.MainNotions.PDVS
