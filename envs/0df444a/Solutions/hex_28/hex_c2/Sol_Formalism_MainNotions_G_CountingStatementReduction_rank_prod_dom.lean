-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.rank_prod_dom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:06:56.897999+00:00
-- url     : https://prove2.me/submissions/10fb535a-dcb2-4e72-b22d-7bb78442157b

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Finset
variable {O : Type} [CommRing O] [IsDomain O]
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (M N : Type) [AddCommGroup M] [Module O M] [AddCommGroup N] [Module O N] :
    Module.rank O (M × N) = Module.rank O M + Module.rank O N := by
  have h := rank_quotient_add_rank_of_isDomain (LinearMap.ker (LinearMap.snd O M N))
  have e1 : ((M × N) ⧸ LinearMap.ker (LinearMap.snd O M N)) ≃ₗ[O] N :=
    (LinearMap.snd O M N).quotKerEquivOfSurjective LinearMap.snd_surjective
  have e2 : M ≃ₗ[O] LinearMap.ker (LinearMap.snd O M N) := by
    rw [LinearMap.ker_snd]
    exact LinearEquiv.ofInjective (LinearMap.inl O M N) LinearMap.inl_injective
  rw [e1.rank_eq, ← e2.rank_eq] at h
  rw [← h, add_comm]
end Formalism.MainNotions.G.CountingStatementReduction
