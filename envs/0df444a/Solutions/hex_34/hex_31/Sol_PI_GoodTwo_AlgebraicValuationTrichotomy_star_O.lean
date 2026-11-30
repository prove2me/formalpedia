-- Prove2me | solution 1 for PI.GoodTwo.AlgebraicValuationTrichotomy.star_O
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:41:29.705582+00:00
-- url     : https://prove2.me/submissions/ad6848c2-5b30-45f3-bee0-ea0111c7d857

import Definitions.hex_59.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_RatIntOfIntegral
import Definitions.hex_14.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_AlgebraMapMkO
import Theorems.hex_f2.hex_dd.Thm_PI_GoodTwo_AlgebraicValuationTrichotomy_algebraMap_mkO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.GoodTwo.AlgebraicValuationTrichotomy.algebraMap_mkO

set_option autoImplicit false
noncomputable section
open PI PI.GoodTwo PI.GoodTwo.AlgebraicValuationTrichotomy
open NumberField QuadraticAlgebra
variable (m : ℕ) [Fact (∀ r : ℚ, r ^ 2 ≠ -(m : ℚ) + 1 * r)]
namespace PI.GoodTwo.AlgebraicValuationTrichotomy
theorem _root_.solution (x y : ℤ) :
    RingOfIntegers.mapRingHom (starRingEnd (Kq m)) (mkO m x y) = mkO m (x + y) (-y) := by
  apply FaithfulSMul.algebraMap_injective (𝓞 (Kq m)) (Kq m)
  show (starRingEnd (Kq m)) (algebraMap (𝓞 (Kq m)) (Kq m) (mkO m x y)) = _
  rw [algebraMap_mkO, algebraMap_mkO, starRingEnd_apply, QuadraticAlgebra.star_mk]
  ext <;> simp
end PI.GoodTwo.AlgebraicValuationTrichotomy
