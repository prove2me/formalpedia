-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FibN.StereoTwo.ell_pp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:20:10.216572+00:00
-- url     : https://prove2.me/submissions/3afdc0d8-fc6a-450a-80a4-265fc43f8ccb

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_e2.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDiagFibreFubini
import Definitions.hex_d0.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SphereMeasureStereographicIntegralStatement
import Definitions.hex_35.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_XiPotentialHessianDecompositionStatement
import Definitions.hex_8b.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedDiscriminantCofactorExpansionStatement
import Definitions.hex_89.hex_54.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EvalW
import Definitions.hex_e0.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SpherePairLogSineMoment
import Theorems.hex_94.hex_6a.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibN_StereoTwo_map_pp
import Theorems.hex_e9.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibN_StereoTwo_ell_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
open GlobalTheory.CompanionTheory.Ar.PB.FibN ReciprocityTheory.ChartRestriction.G.AI GroundTheory.Heights₂.Heights.Inter
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FibN GlobalTheory.CompanionTheory.Ar.PB.FibN.StereoTwo
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB.FibN.StereoTwo
theorem _root_.solution {Ω : Type*} (ℓ : MvPolynomial (Fin 3) ℝ →ₗ[ℝ] ℝ) (u v : Ω → Fin 3 → ℝ)
    (Q : MvPolynomial (Fin 2) ℝ) (p : Ω) :
    ℓ (aeval ![lin3 (u p), lin3 (v p)] Q) =
      ∑ m ∈ (pp u v Q).support, coeff m (pp u v Q) p * ℓ (monomial m 1) := by
  rw [← map_pp, ell_eq ℓ _ _ (support_map_subset _ _)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_map]
  rfl
end GlobalTheory.CompanionTheory.Ar.PB.FibN.StereoTwo
