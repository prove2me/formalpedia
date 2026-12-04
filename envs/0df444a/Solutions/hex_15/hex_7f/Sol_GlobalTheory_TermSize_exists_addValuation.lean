-- Prove2me | solution 1 for GlobalTheory.TermSize.exists_addValuation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:05:09.284572+00:00
-- url     : https://prove2.me/submissions/daaddd35-8527-454d-b0af-3cc5ee70f682

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_82.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValuationsTorusPointsFramesFamilyTerms
import Definitions.hex_21.hex_63.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamCoefVal
import Definitions.hex_9d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValuationThetaRatioEqBilinear
import Definitions.hex_76.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBasisOfCoord
import Definitions.hex_06.hex_23.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TwistBaseChangeOfFinrankSectionsOne
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_33.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TestQuadraticFormEqPsiValuationMul
import Definitions.hex_45.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValuationsTorusExtensionPoints
import Definitions.hex_ab.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AdaptedBasisFourierTermSizesTorusPoint
import Theorems.hex_5e.hex_07.Thm_GlobalTheory_TermSize_exists_rat_log
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_b2.hex_b6.Thm_GlobalTheory_realExtBilin_tmul
import Theorems.hex_b9.hex_81.Thm_GlobalTheory_realExt_tmul
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.realExtBilin_tmul
attribute [local simp] GlobalTheory.realExt_tmul
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.TermSize
namespace GlobalTheory.TermSize
theorem _root_.solution {p : ℕ} [hp : Fact p.Prime] {π : PadicAlgCl p} (h0 : π ≠ 0) (h1 : ‖π‖ < 1) :
    ∃ v : AddValuation (PadicAlgCl p) (WithTop ℚ), ∀ (x : PadicAlgCl p) (q : ℚ),
      ((q : WithTop ℚ) ≤ v x ↔ ‖x‖ ≤ Real.exp (-(q * -Real.log ‖π‖))) ∧
      (v x ≤ (q : WithTop ℚ) ↔ Real.exp (-(q * -Real.log ‖π‖)) ≤ ‖x‖) := by
  have hc : 0 < -Real.log ‖π‖ := neg_pos.2 (Real.log_neg (norm_pos_iff.2 h0) h1)
  have ex : ∀ x : PadicAlgCl p, ∃ q : ℚ, x ≠ 0 → ‖x‖ = Real.exp (-(q * -Real.log ‖π‖)) := fun x => by
    by_cases hx : x = 0
    · exact ⟨0, fun h => absurd hx h⟩
    obtain ⟨a, ha⟩ := exists_rat_log hx
    obtain ⟨b, hb⟩ := exists_rat_log h0
    have hb0 : (b : ℝ) ≠ 0 := fun h => by rw [hb, h] at hc; simp at hc
    refine ⟨a / b, fun _ => ?_⟩
    rw [← Real.exp_log (norm_pos_iff.2 hx), ha, hb]
    congr 1
    push_cast
    field_simp
  generalize -Real.log ‖π‖ = c at hc ex
  classical
  choose r hr using ex
  have mono : ∀ a b : ℚ, Real.exp (-(a * c)) ≤ Real.exp (-(b * c)) ↔ b ≤ a := fun a b => by
    rw [Real.exp_le_exp, neg_le_neg_iff, mul_le_mul_iff_left₀ hc, Rat.cast_le]
  let f : PadicAlgCl p → WithTop ℚ := fun x => if x = 0 then ⊤ else r x
  have f0 : f 0 = ⊤ := if_pos rfl
  have fn : ∀ x, x ≠ 0 → f x = r x := fun x hx => if_neg hx
  have key : ∀ x (q : ℚ), ((q : WithTop ℚ) ≤ f x ↔ ‖x‖ ≤ Real.exp (-(q * c))) ∧
      (f x ≤ (q : WithTop ℚ) ↔ Real.exp (-(q * c)) ≤ ‖x‖) := fun x q => by
    by_cases hx : x = 0
    · subst hx
      rw [f0, norm_zero]
      exact ⟨iff_of_true le_top (Real.exp_pos _).le, iff_of_false (by simp) (not_le.2 (Real.exp_pos _))⟩
    · rw [fn x hx, hr x hx, mono, mono, WithTop.coe_le_coe, WithTop.coe_le_coe]
      exact ⟨Iff.rfl, Iff.rfl⟩
  have keq : ∀ x (q : ℚ), ‖x‖ = Real.exp (-(q * c)) → f x = q := fun x q h =>
    le_antisymm ((key x q).2.2 h.ge) ((key x q).1.2 h.le)
  refine ⟨AddValuation.of f f0 (keq 1 0 (by simp)) (fun x y => ?_) (fun x y => ?_), key⟩
  · by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    rw [fn x hx, fn y hy, ← WithTop.coe_min, (key _ _).1]
    refine (IsUltrametricDist.norm_add_le_max x y).trans (max_le ?_ ?_)
    · rw [hr x hx, mono]; exact min_le_left _ _
    · rw [hr y hy, mono]; exact min_le_right _ _
  · by_cases hx : x = 0
    · simp [hx, f0]
    by_cases hy : y = 0
    · simp [hy, f0]
    rw [fn x hx, fn y hy, ← WithTop.coe_add]
    refine keq _ _ ?_
    rw [norm_mul, hr x hx, hr y hy, ← Real.exp_add]
    congr 1
    push_cast
    ring
end GlobalTheory.TermSize
