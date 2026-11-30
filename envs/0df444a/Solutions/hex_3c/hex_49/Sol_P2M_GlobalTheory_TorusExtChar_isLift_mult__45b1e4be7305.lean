-- Prove2me | solution 1 for P2M_GlobalTheory_TorusExtChar_isLift_mult__45b1e4be7305
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:43:42.730839+00:00
-- url     : https://prove2.me/submissions/1e9bad01-bc33-4da4-83cd-aab25fbd9e45

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_10.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBPull
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_46.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstOfNormPeriodic
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusExtensionComplexPointsEqCharacters
import Theorems.hex_eb.hex_81.Thm_GlobalTheory_TorusExtChar_isLift_gt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.TorusExtChar
open CubeValues SymmetricSemicharacter FrameValue
variable [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
variable {D : Out.DegPre ℂ} {g : ℕ} (u : HolUnif D.P.A D.P.L g)
variable {u} {ct : D.X →+ (Fin g → ℂ)}
namespace GlobalTheory.TorusExtChar
theorem _root_.solution (hc : ∀ x, u.ex (ct x) = D.c x) (z : Fin g → ℂ) (x x' : D.X) :
    IsLift u (Y := Sp ℂ) (Sum.elim (Out.DegPre.gtφ D ℂ (pt u z) x) (Out.DegPre.gtφ D ℂ (pt u z) x'))
      (𝟙 _) (Sum.elim ![ct x + z, ct x, z, 0] ![ct x' + z, ct x', z, 0]) := by
  rintro (k | k)
  exacts [isLift_gt hc z _ k, isLift_gt hc z _ k]
end GlobalTheory.TorusExtChar
