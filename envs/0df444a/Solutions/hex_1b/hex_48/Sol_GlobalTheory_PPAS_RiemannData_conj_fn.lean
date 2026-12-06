-- Prove2me | solution 1 for GlobalTheory.PPAS.RiemannData.conj_fn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:06:08.588634+00:00
-- url     : https://prove2.me/submissions/ed5549c7-8306-4f21-a8d0-2d9e241dd506

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_73.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniformisationOfComplexConjugateKeyDatum
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_cb.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjRiemannData
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open Limits (pullback)
open GlobalTheory.ArchMetricCompare (cj cjPt_comp val_cj)
open scoped CategoryTheory.Obj
open GlobalTheory
open GlobalTheory.PPAS GlobalTheory.PPAS.RiemannData
variable {S : Scheme.{0}} {P : PPAS S} {y : Sp ℂ ⟶ S} (d : P.RiemannData y)
namespace GlobalTheory.PPAS.RiemannData
theorem _root_.solution (W : P.A.left.Opens) (f : Γ(P.A.left, W)) (z : Fin P.g → ℂ) :
    d.conj.fn W f z = star (d.fn W f (star z)) := by
  have e : (d.conj.u.ex z).left ≫ d.conj.φ = cj ≫ (show Sp ℂ ⟶ _ from (d.u.ex (star z)).left) ≫ d.φ :=
    ArchMetricCompare.cjPt_comp' (isGrpPullback_pullback d.B cj) _
  unfold fn
  rw [← Points.valAt'_eq_valR, ← Points.valAt'_eq_valR]
  exact (congrArg (valAt' · W f) e).trans (val_cj _ _ _)
end GlobalTheory.PPAS.RiemannData
