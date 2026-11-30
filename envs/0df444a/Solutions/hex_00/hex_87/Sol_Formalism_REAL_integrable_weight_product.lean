-- Prove2me | solution 1 for Formalism.REAL.integrable_weight_product
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T14:19:16.115334+00:00
-- url     : https://prove2.me/submissions/e93ff408-1dd6-4747-b8f2-798331c9de5f

import Definitions.hex_d9.hex_19.Def_Formalism_RealPlaceAnalysis_SmoothVectorGrowthBound
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_c1.hex_94.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexificationHolds
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_d7.hex_69.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CasComm
import Definitions.hex_6e.hex_3d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SmoothOnGroupSum
import Definitions.hex_d3.hex_a8.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IntegrableComplexContinuousBoundedSupport
import Theorems.hex_d9.hex_86.Thm_Formalism_REAL_smooth_on_group_conj
import Theorems.hex_87.hex_7f.Thm_Formalism_REAL_vanishing_outside_mul_left
import Theorems.hex_f2.hex_51.Thm_Formalism_REAL_integrable_of_vanishing_outside
import Theorems.hex_55.hex_af.Thm_Formalism_REAL_smooth_weight
import Theorems.hex_42.hex_cc.Thm_Formalism_REAL_weight_vanishing_outside

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped ContDiff ENNReal
set_option linter.unusedSimpArgs false
noncomputable section
open Formalism Formalism.REAL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {ε : Fin n → Bool}
namespace Formalism.REAL
theorem _root_.solution (hl : HhLip) (a : ℝ) {R : ℝ} (hR : 0 < R) {u h : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hu : SmoothOnG ε u) (hh' : SmoothOnG ε h) :
    Integrable (fun g : UJ ε => radialWeight a R (toM g) * u (toM g) * starRingEnd ℂ (h (toM g)))
      (muG ε) :=
  integrable_of_vanishing_outside (f := fun x => radialWeight a R x * u x * starRingEnd ℂ (h x))
    (smooth_on_group_mul (smooth_on_group_mul (smooth_weight hl a R) hu) (smooth_on_group_conj hh'))
    (vanishing_outside_mul_left _ (vanishing_outside_mul_left _ (weight_vanishing_outside a hR)))
end Formalism.REAL
