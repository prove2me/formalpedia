-- Prove2me | solution 1 for GlobalTheory.FrameMove.exists_carry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:39:18.766877+00:00
-- url     : https://prove2.me/submissions/6788ddc4-8475-47f5-a9a0-b70cb3d5afec

import Mathlib
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_e8.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegPFree
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_63.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFibreSimplyTransitive
import Definitions.hex_62.hex_3f.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_CubeMapTripleProductUnique
import Definitions.hex_55.hex_f5.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_CarriedGeneratorUnique
import Definitions.hex_13.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueFramedPointMoveUniversalTriple
import Theorems.hex_f7.hex_64.Thm_GlobalTheory_FrameMove_mem_pullOne
import Theorems.hex_db.hex_39.Thm_GlobalTheory_FrameMove_idx_eq
import Theorems.hex_a4.hex_c7.Thm_GlobalTheory_FrameMove_sec_trans_one
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_c6.hex_c0.Thm_GlobalTheory_EndDivisible_gs_appLE
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_9a.hex_55.Thm_GlobalTheory_KuennethOne_glue
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_8e.hex_1f.Thm_GlobalTheory_MulFinite_gs_appLE
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_93.hex_60.Thm_GlobalTheory_TorusNil_exists_chart
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_e8.hex_c7.Thm_GlobalTheory_VeryAmplePow_gs_appLE
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FrameMove
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'}
namespace GlobalTheory.FrameMove
theorem _root_.solution (hL : L.IsLB) (hL' : L'.IsLB) (p : Y ⟶ X) (p' : Y' ⟶ X') (q : Y ⟶ Y')
    (U : ∀ j i, Γ(Y, p ⁻¹ᵁ L.U j ⊓ q ⁻¹ᵁ p' ⁻¹ᵁ L'.U i)ˣ)
    (hU : ∀ (y : Y) j j' i i', p y ∈ L.U j → p y ∈ L.U j' → p' (q y) ∈ L'.U i → p' (q y) ∈ L'.U i' →
      gm (𝟙 Y) y _ (U j i) = gm p y _ (L.g j j') * (gm (q ≫ p') y _ (L'.g i i'))⁻¹ * gm (𝟙 Y) y _ (U j' i'))
    (s' : LB.Sec (pullOne L' p')) :
    ∃ s : LB.Sec (pullOne L p), ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) j i, p (r z) ∈ L.U j → p' (q (r z)) ∈ L'.U i →
      gs r z ((pullOne L p).U (fun _ => j)) (s.f (fun _ => j)) =
        (gm r z _ (U j i)).val * gs (r ≫ q) z ((pullOne L' p').U (fun _ => i)) (s'.f (fun _ => i)) := by
  have glue : ∀ j : L.ι, ∃ a : Γ(Y, (pullOne L p).U (fun _ => j)), ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) i,
      p (r z) ∈ L.U j → p' (q (r z)) ∈ L'.U i → gs r z _ a =
        (gm r z _ (U j i)).val * gs (r ≫ q) z ((pullOne L' p').U (fun _ => i)) (s'.f (fun _ => i)) := by
    intro j
    have le : ∀ i, p ⁻¹ᵁ L.U j ⊓ q ⁻¹ᵁ p' ⁻¹ᵁ L'.U i ≤ q ⁻¹ᵁ (pullOne L' p').U (fun _ => i) :=
      fun i y hy => mem_pullOne.2 hy.2
    have le' : ∀ i, p ⁻¹ᵁ L.U j ⊓ q ⁻¹ᵁ p' ⁻¹ᵁ L'.U i ≤ (pullOne L p).U (fun _ => j) :=
      fun i y hy => mem_pullOne.2 hy.1
    obtain ⟨u, hu⟩ : ∃ u : ∀ i, Γ(Y, p ⁻¹ᵁ L.U j ⊓ q ⁻¹ᵁ p' ⁻¹ᵁ L'.U i), ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) i,
        r z ∈ p ⁻¹ᵁ L.U j ⊓ q ⁻¹ᵁ p' ⁻¹ᵁ L'.U i → gs r z _ (u i) =
          (gm r z _ (U j i)).val * gs (r ≫ q) z ((pullOne L' p').U (fun _ => i)) (s'.f (fun _ => i)) :=
      ⟨fun i => (U j i).val * (q.appLE _ _ (le i)).hom (s'.f (fun _ => i)), fun Z r z i hz =>
        (gs_mul r z _ hz _ _).trans (congrArg₂ (· * ·) (gs_unit r z _ hz _) (gs_appLE q _ _ (le i) r z hz _))⟩
    obtain ⟨a, ha, -⟩ := Y.sheaf.existsUnique_gluing' (fun i => p ⁻¹ᵁ L.U j ⊓ q ⁻¹ᵁ p' ⁻¹ᵁ L'.U i)
      ((pullOne L p).U (fun _ => j)) (fun i => homOfLE (le' i)) (fun y hy => by
        obtain ⟨k, hk⟩ := exists_chart hL' (p' (q y))
        exact TopologicalSpace.Opens.mem_iSup.2 ⟨k, mem_pullOne.1 hy, hk⟩) u
      (fun k k' => fn_ext (V := (p ⁻¹ᵁ L.U j ⊓ q ⁻¹ᵁ p' ⁻¹ᵁ L'.U k) ⊓ (p ⁻¹ᵁ L.U j ⊓ q ⁻¹ᵁ p' ⁻¹ᵁ L'.U k'))
        fun y hy => by
        refine (gs_res (𝟙 Y) y inf_le_left hy _).trans (Eq.trans ?_ (gs_res (𝟙 Y) y inf_le_right hy _).symm)
        have hj : p y ∈ L.U j := hy.1.1
        rw [hu _ _ y k hy.1, hu _ _ y k' hy.2, Category.id_comp, sec_trans_one s' q y hy.1.2 hy.2.2,
          hU y j j k k' hj hj hy.1.2 hy.2.2, gm_self hL p y hj,
          _root_.one_mul, Units.val_mul, _root_.mul_assoc, mul_left_comm (gm (𝟙 Y) y _ (U j k')).val,
          Units.inv_mul_cancel_left])
    refine ⟨a, fun Z r z k h₁ h₂ => ?_⟩
    have hz : r z ∈ p ⁻¹ᵁ L.U j ⊓ q ⁻¹ᵁ p' ⁻¹ᵁ L'.U k := ⟨h₁, h₂⟩
    exact (gs_res r z (le' k) hz a).symm.trans ((congrArg (gs r z _) (ha k)).trans (hu Z r z k hz))
  choose a ha using glue
  obtain ⟨b, hb⟩ : ∃ b : ∀ J : Fin 1 → L.ι, Γ(Y, (pullOne L p).U J), ∀ j, b (fun _ => j) = a j :=
    ⟨fun J => (Y.presheaf.map (eqToHom (congrArg (pullOne L p).U (idx_eq J))).op).hom (a (J 0)), fun j => by simp⟩
  refine ⟨⟨b, fun (J J' : Fin 1 → L.ι) => ?_⟩, fun Z r z j i h₁ h₂ => (congrArg _ (hb j)).trans (ha j Z r z i h₁ h₂)⟩
  rw [idx_eq J, idx_eq J']
  generalize J 0 = j
  generalize J' 0 = j'
  refine fn_ext fun y hy => ?_
  obtain ⟨k, hk⟩ := exists_chart hL' (p' (q y))
  have hj : p y ∈ L.U j := mem_pullOne.1 hy.1
  have hj' : p y ∈ L.U j' := mem_pullOne.1 hy.2
  have g : gm (𝟙 Y) y _ ((pullOne L p).g (fun _ => j) (fun _ => j')) = gm p y _ (L.g j j') :=
    (gm_linComb L _ _ (𝟙 Y) y _ _ hy.1 hy.2).trans (by rw [Fin.prod_univ_one, zpow_one, Category.id_comp])
  rw [gs_res _ y _ hy, gs_mul _ y _ hy, gs_res _ y _ hy, gs_unit _ y _ hy, g, hb, hb,
    ha j _ (𝟙 Y) y k hj hk, ha j' _ (𝟙 Y) y k hj' hk, hU y j j' k k hj hj' hk hk, gm_self hL' (q ≫ p') y hk,
    inv_one, _root_.mul_one, Units.val_mul, _root_.mul_assoc]
end GlobalTheory.FrameMove
