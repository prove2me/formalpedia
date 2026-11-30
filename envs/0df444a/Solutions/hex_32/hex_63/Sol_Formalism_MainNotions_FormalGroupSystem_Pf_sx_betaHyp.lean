-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.sx_betaHyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:00:45.391406+00:00
-- url     : https://prove2.me/submissions/025e6029-873a-4710-bd20-fd105738932c

import Definitions.hex_4c.hex_0f.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_BiadditiveFirstVariable
import Definitions.hex_bb.hex_3f.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_BiadditiveSecondVariable
import Theorems.hex_6a.hex_81.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_biadditive_second_variable
import Theorems.hex_85.hex_44.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_conj
import Theorems.hex_e1.hex_a4.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_biadditive_first_variable
import Theorems.hex_b0.hex_ff.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_divAB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (lgF Gser IsLawOfLog cob at1 in3 d1 swap2 DivAB BetaHyp UnrOK)
attribute [local instance] Formalism.InvariantFactorPaths.G7.WModel.nf sx_charZero
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution {F be : MvPowerSeries (Fin 2) (K0 p)} (hF : IsLawOfLog p F) (h : BeProp p be) :
    BetaHyp p F (inParam p be) :=
  ⟨sx_divAB p h, biadditive_first_variable hF h, biadditive_second_variable hF h, fun ζ hζ => sx_conj h ζ hζ⟩
end Formalism.MainNotions.FormalGroupSystem.Pf
