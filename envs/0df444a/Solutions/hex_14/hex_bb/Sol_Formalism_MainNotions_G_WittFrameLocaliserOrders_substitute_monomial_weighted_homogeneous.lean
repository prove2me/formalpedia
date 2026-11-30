-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.substitute_monomial_weighted_homogeneous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:06:06.757494+00:00
-- url     : https://prove2.me/submissions/05e8acc5-3fb6-4285-a043-31411ba0da56

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_7a.hex_0d.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_substitute_variable_weighted_homogeneous
import Theorems.hex_40.hex_66.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_subst_C_alt
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {n' k : ℕ}
variable {O : Type} [CommRing O] [IsDomain O]
variable {p : ℕ} [Fact p.Prime] [NeZero n'] [Algebra (WF p n') O]
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (w : O) (r : ℕ) (g : Matrix (Fin k) (Fin k) (WF p n')) (m : TV n' k →₀ ℕ)
    (a : KK O) :
    IsWeightedHomogeneous (coordinatePositionWeight n' k) (subst p n' O w n' r g (monomial m a)) (Finsupp.weight (coordinatePositionWeight n' k) m) := by
  rw [monomial_eq, map_mul, Finsupp.prod, map_prod, subst_C_alt]
  apply IsWeightedHomogeneous.C_mul
  rw [Finsupp.weight_apply, Finsupp.sum]
  apply IsWeightedHomogeneous.prod
  intro v _
  rw [map_pow]
  exact (substitute_variable_weighted_homogeneous w r g v).pow _
end Formalism.MainNotions.G.WittFrameLocaliserOrders
