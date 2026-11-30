-- Prove2me | solution 1 for GlobalTheory.FormalPoint.formEq_of_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T07:42:13.20328+00:00
-- url     : https://prove2.me/submissions/4ed4eaca-e7b1-4fbe-b7ea-e988862effc8

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_55.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitTorusHomProperTrivialField
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_b2.hex_23.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPushoutQuotientMap
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Theorems.hex_ae.hex_34.Thm_P2M_GlobalTheory_FormalPoint_prod_O__8292cf2928e5
import Theorems.hex_a7.hex_6d.Thm_P2M_GlobalTheory_FormalPoint_prod_gt_T_73e3086d88df

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FormalPoint
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R} {e : ℕ}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
variable (c : GtCoord I D e G)
namespace GlobalTheory.FormalPoint
theorem _root_.solution {T T' : Over (Spec (CommRingCat.of R))} (b : T ⟶ D.P.A) (r : T' ⟶ T)
    (x : T' ⟶ (Over.map (thick R I e)).obj (thickObj R I e G)) (h : x ≫ c.pG = r ≫ b) (χ : D.X) :
    FormEq (fun k => x.left ≫ D.Oφ c.pG χ k) Oinvε (fun k => r.left ≫ DegPre.gtφT D T b χ k) DegPre.gtε :=
  fun U _ f => (prod_Oφ x c.pG χ f).trans (by rw [h]; exact (prod_gtφT r b χ f).symm)
end GlobalTheory.FormalPoint
