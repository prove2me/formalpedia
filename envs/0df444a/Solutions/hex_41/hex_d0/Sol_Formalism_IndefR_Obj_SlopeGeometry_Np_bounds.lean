-- Prove2me | solution 1 for Formalism.IndefR.Obj.SlopeGeometry.Np_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:01:41.455534+00:00
-- url     : https://prove2.me/submissions/063e6221-b62b-4897-9aa8-119ee726ba25

import Definitions.hex_50.hex_e2.Def_Formalism_LocalToGlobal_IndefiniteReal_LeafObjects_OnObjOf3XEq
import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_e6.hex_54.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_LeastMultipleEightGeBound
import Definitions.hex_93.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_TheoremA
import Definitions.hex_f7.hex_2d.Def_Development_WeilBound_SupplementaryPages_FaceFrameMatrix
import Definitions.hex_23.hex_51.Def_Formalism_LocalToGlobal_IndefiniteReal_LeafObjects_LiftDataTimeEqWeightTime
import Theorems.hex_e1.hex_5e.Thm_Formalism_IndefR_Obj_SlopeGeometry_pp_add_jp
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open scoped ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.Obj Formalism.IndefR.Obj.SlopeGeometry
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Indef.Tree Formalism.IndefR.Links IxMeans IxMeans.MeansTie IxMeans.MeansTie2
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (conjEmb)
variable (D : D7) (P : SlopeBoundParameters) (i : Fin D.R.m)
namespace Formalism.IndefR.Obj.SlopeGeometry
theorem _root_.solution : 8 * D.R.f * D.R.r + 4 ≤ Np D i ∧ Np D i ≤ 16 * D.R.f * D.R.r ^ 2 + 8 := by
  have h := pp_add_jp D i
  have hk := D.R.m_add_three_le_k
  have hr : 1 ≤ D.R.r := by unfold Ranks.r; omega
  have hf : 1 ≤ D.R.f := by
    have := And.intro (Nat.one_le_two_pow (n := D.R.e)) (show 0 < D.R.ord by positivity)
    unfold Ranks.f Ranks.n; omega
  have h1 : pp D i * (pp D i + 1) + jp D i * (jp D i + 1) ≤ 2 * D.R.r ^ 2 := by rw [← h] at hr ⊢; nlinarith
  have h2 : D.R.f * (pp D i * (pp D i + 1) + jp D i * (jp D i + 1)) ≤ D.R.f * (2 * D.R.r ^ 2) := Nat.mul_le_mul_left _ h1
  have h3 : D.R.f * D.R.r ≤ D.R.f * D.R.r ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
  have h4 : 1 ≤ D.R.f * D.R.r := Nat.mul_pos hf hr
  have e1 : D.R.f * (2 * D.R.r ^ 2) = 2 * (D.R.f * D.R.r ^ 2) := by ring
  have e2 : 16 * D.R.f * D.R.r ^ 2 = 16 * (D.R.f * D.R.r ^ 2) := by ring
  have e3 : 8 * D.R.f * D.R.r = 8 * (D.R.f * D.R.r) := by ring
  unfold Np
  rw [e2, e3]
  rw [e1] at h2
  omega
end Formalism.IndefR.Obj.SlopeGeometry
