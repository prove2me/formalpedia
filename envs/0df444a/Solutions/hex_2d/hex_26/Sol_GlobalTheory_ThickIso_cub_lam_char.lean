-- Prove2me | solution 1 for GlobalTheory.ThickIso.cub_lam_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:47:37.967902+00:00
-- url     : https://prove2.me/submissions/e5b3c92c-074c-4e22-99d5-6e2e00980954

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_3c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGrpPullbackThick
import Definitions.hex_44.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GtCoordCompatOfPull
import Definitions.hex_ad.hex_00.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsThickIsoOfIsPullDeg
import Theorems.hex_60.hex_f2.Thm_GlobalTheory_ThickIso_cPoint_comp_abHom
import Theorems.hex_e9.hex_b8.Thm_GlobalTheory_ThickIso_lam_comm
import Theorems.hex_58.hex_3e.Thm_GlobalTheory_ThickIso_cub_lam
import Theorems.hex_45.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThickIso
open GlobalTheory.TorusCoord GlobalTheory.TorusCoordPull
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D D' : DegPre R}
variable (hD : IsPullDeg (RingHom.id R) D D')
variable {e : ℕ} {G G' : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']
  (g : GtCoord I D e G) (g' : GtCoord I D' e G')
variable {hD g g'}
variable (hD g g')
namespace GlobalTheory.ThickIso
theorem _root_.solution (hG : GlobalFnsSt) {T : Over (Spec (CommRingCat.of R))} {z : T.left} {J J'}
    (hJ : Good D.P.L z J) (hJ' : Good D'.P.L z J') (χ χ' : D'.X) (b : T ⟶ D'.P.A) :
    cubV D.cub z J (cP D T (hD.xe χ)) (cP D T (hD.xe χ')) (b ≫ abHom hD) * lam hD z J J' b (cP D' T (χ + χ')) =
      lam hD z J J' b (cP D' T χ) * lam hD z J J' b (cP D' T χ') * cubV D'.cub z J' (cP D' T χ) (cP D' T χ') b := by
  have h := cub_lam hD hG hJ hJ' (cP D' T χ) (cP D' T χ') b
  rw [cPoint_comp_abHom, cPoint_comp_abHom, ← cPoint_add] at h
  rw [lam_comm hD z J J' b (cP D' T (χ + χ')), lam_comm hD z J J' b (cP D' T χ),
    lam_comm hD z J J' b (cP D' T χ')]
  exact h
end GlobalTheory.ThickIso
