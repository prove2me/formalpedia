-- Prove2me | solution 1 for PositivityTheory.HtPt.Aig.pfCoord_of_system
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:06:16.522151+00:00
-- url     : https://prove2.me/submissions/07868d1b-3b76-4ab9-8251-237ac8de5690

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_3e.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmIUnique
import Definitions.hex_37.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ArithVarZero
import Definitions.hex_cf.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiHomogRenameCoordPow
import Definitions.hex_ca.hex_e3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PfCoordOfSystem
import Theorems.hex_ca.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_IsFamily_isRFamily_2e8e6ad703cd
import Theorems.hex_b2.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_Inter_PushforwardArithIntersection_isSmoothHerm_pull_a18a49e18ba9
import Theorems.hex_92.hex_91.Thm_P2M_GroundTheory_Heights__Heights_Inter_PushforwardArithIntersection_proof_f5a8d74a2887
import Theorems.hex_f3.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Inter_ThmIUnique_proof_f17f8e3746d5
import Theorems.hex_a9.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_Inter_arithVarZero_56f17dda19d2
import Theorems.hex_3a.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_AI_I2_IsIntersectionFamily_isRFamily


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Aig
open ReciprocityTheory.ChartRestriction.G.AI.I2
namespace PositivityTheory.HtPt.Aig
theorem _root_.solution :
    ReciprocityTheory.ChartRestriction.G.Geo.ArithIntersectionSystemStatement → PFCoordStatement := by
  rintro ⟨II, hSys, -, hPF, -⟩
  intro I hI K _ ι _ K' _ ι' _ κ v Ω _ _ y d L L' hv hP' hP hL hL'
  have hU : UniqueStatement :=
    GroundTheory.Heights₂.Heights.Inter.ThmIUnique.proof GroundTheory.Heights₂.Heights.Inter.arithVarZero
  have hd : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · exact absurd hP (GroundTheory.Heights₂.Heights.Inter.arithVarZero K ι _)
    · exact h
  have hL's : ∀ j, IsSmoothHerm (L' j) := fun j =>
    GroundTheory.Heights₂.Heights.Inter.PushforwardArithIntersection.isSmoothHerm_pull hv (hL j) (hL' j)
  have e1 : I K' ι' (mCoordIdeal y) d L' = II K' ι' (mCoordIdeal y) d L' :=
    hU K' ι' (I K' ι') (II K' ι') (IsIntersectionFamily.isRFamily (hI K' ι'))
      (IsIntersectionFamily.isRFamily (hSys K' ι')) _ d L' hd hP' hL's
  have e2 : I K ι (imageZ v (mCoordIdeal y)) d L = II K ι (imageZ v (mCoordIdeal y)) d L :=
    hU K ι (I K ι) (II K ι) (IsIntersectionFamily.isRFamily (hI K ι))
      (IsIntersectionFamily.isRFamily (hSys K ι)) _ d L hd hP hL
  rw [e1, e2]
  exact hPF K ι K' ι' κ v Ω y d L L' hv hP' hP hL hL'
end PositivityTheory.HtPt.Aig
