-- Prove2me | solution 1 for GlobalTheory.T.root_model_geometric_generic_number
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:42:43.484251+00:00
-- url     : https://prove2.me/submissions/0e3afa4d-4629-439b-b60c-eb60f90dc1c0

import Mathlib
import Definitions.hex_3b.hex_55.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootModelGeometricGenericNumber
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_8c.hex_37.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootModelGeometricGenericNumberStatement
import Theorems.hex_7f.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_Num_GeoModel_geoFun_toA_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (M : RootModel Ψ N) [DecidableEq M.K] (II : IntersectionSystem), IsIntersectionSystem II → ∀ (F : RP Ψ N), F.IsHomogeneous (dimFl Ψ N) → M.geoFun (toA F) = genNum ℚ (extTo ℚ M.P) M.xdeg F [] / (M.δ : ℝ) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Num.GeoModel.geoFun_toA_eq | exact GlobalTheory.CompanionTheory.Ar.Num.GeoModel.geoFun_toA_eq | (intros; apply GlobalTheory.CompanionTheory.Ar.Num.GeoModel.geoFun_toA_eq <;> assumption)
end _root_.GlobalTheory.T
