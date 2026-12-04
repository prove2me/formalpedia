-- Prove2me | solution 1 for GlobalTheory.ThetaUnit.IsPullTerm.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:12:40.040179+00:00
-- url     : https://prove2.me/submissions/7f36baf8-8056-439a-8615-1239e9a3e0d3

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_7b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsExpandsAtOfIntegral
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
import Theorems.hex_3f.hex_e4.Thm_GlobalTheory_ThetaUnit_isPullTerm_iff
import Theorems.hex_b6.hex_98.Thm_P2M_GlobalTheory_FieldBaseChange_sec_ext__7d36e2669680
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
  NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ThetaUnit
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {B₀ : Scheme.{0}} {M₀ : LB B₀} {φ : D.P.A.left ⟶ B₀}
  {w : LB.Iso D.P.L (M₀.pull φ)} {th : M₀.Sec}
namespace GlobalTheory.ThetaUnit
namespace IsPullTerm
theorem _root_.solution (hM : M₀.IsLB) {t t' : D.SecB 1 0} (h : IsPullTerm D φ w th t)
    (h' : IsPullTerm D φ w th t') : t = t' := sec_ext' D.P.isLB fun y J hJ => by
  obtain ⟨j₀, hy⟩ := exists_chart hM (φ y)
  exact (Units.mul_right_inj _).1 ((isPullTerm_iff.1 h y J j₀ hJ hy).symm.trans (isPullTerm_iff.1 h' y J j₀ hJ hy))
end IsPullTerm
end GlobalTheory.ThetaUnit
