-- Prove2me | solution 2 for Formalism.MainNotions.V.Pf.V2.Calc.E2.aaHom_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:57:13.545554+00:00
-- url     : https://prove2.me/submissions/65605d2b-e2b5-4ef5-b675-cb7a6ec63bf5

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_9b.hex_14.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerIndependenceOfOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
open Formalism.MainNotions.V.Pf.V2.Calc.E2
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (s t : R)
open LinearMap (lsmul)
theorem solution (x : LinearMap.ker (lsmul R (LinearMap.ker (lsmul R M s)) t)) :
    ((aaHom s t x).1.1 : M) = x.1.1 := by 
  rfl
