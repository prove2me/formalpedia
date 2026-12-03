-- Prove2me | solution 1 for GlobalTheory.UT.PullDescent.exists_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T08:09:07.342948+00:00
-- url     : https://prove2.me/submissions/fdaf92ef-90c7-47ef-ba32-06229305edc0

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_dc.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RigidifiedIsoRespectsCubeAndSymmetry
import Definitions.hex_ae.hex_82.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ComparisonTorusInvariant
import Definitions.hex_5c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationPolarisationsAgreeAtLevel
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleIffVeryAmpleBy
import Definitions.hex_1c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqTopOfClosedFibre
import Definitions.hex_91.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceThickening
import Definitions.hex_08.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqTopOfThick
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_e3.hex_15.Thm_GlobalTheory_FourthSide_gm_pull_g
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_8d.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_up
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_46.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_of_gm
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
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
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.PullDescent
variable {X Y Y₃ E B G P S₀ : Scheme.{0}} {K K' : Type} [Fintype K] [Fintype K'] {ε : K → ℤ}
namespace GlobalTheory.UT.PullDescent
theorem _root_.solution {L : LB G} {M : LB B} (hL : L.IsLB) (hM : M.IsLB) {f : E ⟶ G} {p : E ⟶ B}
    {w : LB.Iso (L.pull f) (M.pull p)} (hw : w.IsGen) (φ : K → (Y ⟶ E)) {φf : K → (Y ⟶ G)} {φp : K → (Y ⟶ B)}
    (hf : ∀ k, φ k ≫ f = φf k) (hp : ∀ k, φ k ≫ p = φp k) (b : LB.Gen (LB.LinComb L φf ε)) (hb : b.IsGen) :
    ∃ t : LB.Gen (LB.LinComb M φp ε), t.IsGen ∧ ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (JG) (J),
      Good L z JG → Good M z J → val t r z J = val b r z JG *
        ∏ k, gw w (r ≫ φ k) z (J ((r ≫ φ k) ≫ p)) (fun _ => JG ((r ≫ φ k) ≫ f)) ^ ε k := by
  obtain rfl : φf = fun k => φ k ≫ f := funext fun k => (hf k).symm
  obtain rfl : φp = fun k => φ k ≫ p := funext fun k => (hp k).symm
  have hLf : (L.pull f).IsLB := pull_isLB hL f

  have le : ∀ Q : K → (L.pull f).ι,
      LB.wchart (L.pull f) φ Q ≤ LB.wchart L (fun k => φ k ≫ f) (fun k => Q k PUnit.unit) :=
    fun Q y hy => Set.mem_iInter.2 fun k => by
      have h := (mem_pull (L := L) (F := f) (x := φ k y)).1 (Set.mem_iInter.1 hy k)
      simpa using h
  let a : LB.Gen (LB.LinComb (L.pull f) φ ε) := ⟨fun Q => res (le Q) (b.s fun k => Q k PUnit.unit)⟩
  have ha_gm : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (Q : K → (L.pull f).ι),
      r z ∈ LB.wchart (L.pull f) φ Q → gm r z (LB.wchart (L.pull f) φ Q) (a.s Q) =
        gm r z (LB.wchart L (fun k => φ k ≫ f) (fun k => Q k PUnit.unit)) (b.s fun k => Q k PUnit.unit) :=
    fun Z r z Q hz => gm_res r z (le Q) hz _
  have ha : a.IsGen := by
    refine isGen_of_gm a fun y Q Q' hy hy' => ?_
    rw [ha_gm Y (𝟙 Y) y Q hy, ha_gm Y (𝟙 Y) y Q' hy', gen_trans hb (𝟙 Y) y (le Q hy) (le Q' hy')]
    congr 1
    unfold trF
    refine Finset.prod_congr rfl fun k _ => ?_
    congr 1
    have h₁ : f ((𝟙 Y ≫ φ k) y) ∈ L.U (Q k PUnit.unit) := by
      simpa using (mem_pull (L := L) (F := f) (x := φ k y)).1 (Set.mem_iInter.1 hy k)
    have h₂ : f ((𝟙 Y ≫ φ k) y) ∈ L.U (Q' k PUnit.unit) := by
      simpa using (mem_pull (L := L) (F := f) (x := φ k y)).1 (Set.mem_iInter.1 hy' k)
    rw [← Category.assoc]
    exact (GlobalTheory.FourthSide.gm_pull_g L f (𝟙 Y ≫ φ k) y _ _ h₁ h₂).symm
  obtain ⟨t, ht, hv⟩ := exists_up ((isGen_iff w).1 hw) hM hLf a ha
  refine ⟨t, ht, fun Z r z JG J hJG hJ => ?_⟩
  have hP : r z ∈ LB.wchart M (fun k => φ k ≫ p) (fun k => J ((r ≫ φ k) ≫ p)) := by
    simpa only [Category.assoc] using Good.mem hJ (fun k => φ k ≫ p) r
  have hQ : r z ∈ LB.wchart (L.pull f) φ (fun k _ => JG ((r ≫ φ k) ≫ f)) :=
    Set.mem_iInter.2 fun k => (mem_pull (L := L) (F := f) (x := φ k (r z))).2 (by simpa using hJG ((r ≫ φ k) ≫ f))
  rw [val_of t r z J (fun k => J ((r ≫ φ k) ≫ p)) (fun k => by simp), hv Z r z _ _ hP hQ, ha_gm Z r z _ hQ,
    ← val_of b r z JG (fun k => JG ((r ≫ φ k) ≫ f)) (fun k => by simp)]
  unfold pw
  exact mul_comm _ _
end GlobalTheory.UT.PullDescent
