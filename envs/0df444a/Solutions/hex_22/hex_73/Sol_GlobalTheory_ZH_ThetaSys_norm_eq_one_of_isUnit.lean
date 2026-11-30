-- Prove2me | solution 1 for GlobalTheory.ZH.ThetaSys.norm_eq_one_of_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:33:05.901943+00:00
-- url     : https://prove2.me/submissions/f02aed27-68fb-4e81-9308-a9cee6d2b22f

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_09.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NormNatCastPadicAlgClOfCoprime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.ZH
open Classical
open GlobalTheory.ZH.ThetaSys
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : ThetaSys o Ω)
variable {S}
variable (S)
variable {S}
variable (S)
namespace GlobalTheory.ZH.ThetaSys
theorem _root_.solution {p : ℕ} [Fact p.Prime] {y : S.R →+* PadicAlgCl p}
    (hy : ∀ a : o, ‖y (algebraMap o S.R a)‖ ≤ 1) {a : o} (ha : IsUnit a) : ‖y (algebraMap o S.R a)‖ = 1 := by
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  have h : ‖y (algebraMap o S.R a)‖ * ‖y (algebraMap o S.R b)‖ = 1 := by
    rw [← norm_mul, ← map_mul, ← map_mul, hb, map_one, map_one, norm_one]
  nlinarith [hy a, hy b, norm_nonneg (y (algebraMap o S.R a)), norm_nonneg (y (algebraMap o S.R b))]
end GlobalTheory.ZH.ThetaSys
