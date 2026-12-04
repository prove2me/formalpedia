-- Prove2me | solution 1 for GlobalTheory.UT.MixedConv.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:51:14.507226+00:00
-- url     : https://prove2.me/submissions/46e56efc-44d5-4e22-95fd-ddd2908d8ce6

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_80.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GenCalc
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSumReindex
import Definitions.hex_41.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalEqZeroOfSumMulCoord
import Definitions.hex_a2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_StalkMapInjectiveOfFlat
import Definitions.hex_82.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SumFCalculus
import Definitions.hex_2e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFrameRatio
import Definitions.hex_db.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdicSumSectionsOfFiniteSumsOnThickeningsStatement
import Definitions.hex_64.hex_34.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalEqZeroOfIndepCombStatement
import Definitions.hex_de.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CrossRelationGivesConvolutionRelation
import Theorems.hex_04.hex_b6.Thm_GlobalTheory_UT_MixedConv_exists_mix
import Theorems.hex_5c.hex_c0.Thm_GlobalTheory_UT_MixedConv_level
import Theorems.hex_59.hex_c7.Thm_GlobalTheory_UT_MixedConv_exists_frame
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_e9.hex_6b.Thm_GlobalTheory_T_adicSum_sections_of_finite_sums_on_thickenings
import Theorems.hex_d9.hex_a8.Thm_GlobalTheory_UT_CoefBasic_cst_eq
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_cf.hex_aa.Thm_P2M_GlobalTheory_FieldBaseChange_sval_smul__9bcebbd1d3c5
import Theorems.hex_dc.hex_f9.Thm_P2M_GlobalTheory_FieldBaseChange_sval_sum__11871ebd81a9
import Theorems.hex_07.hex_f5.Thm_P2M_GlobalTheory_FieldBaseChange_sval_zero__c17798940263
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP
import Theorems.hex_4f.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gt_mul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_72.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_cub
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
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.MixedConv
open GlobalTheory.FieldBaseChange
variable {R : Type} [CommRing R] [IsDomain R] [CharZero R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] {U : UnifPre I D A G} (E : EndU U)
  {F : Type} [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F]
namespace GlobalTheory.UT.MixedConv
theorem _root_.solution (hL : LL) (hR : AdmBase R I) (j j' : ℕ) {N : Type} [Fintype N] (ρ : N → R) (σ : N → H0 U.LG.L j)
    (σ' : N → H0 U.LG.L j')
    (f : N → ∀ α : D.toPre.X, D.toPre.SecB j α) (f' : N → ∀ α : D.toPre.X, D.toPre.SecB j' α)
    (hE : ∀ ν e, U.ExpandsAt e j (σ ν) (f ν)) (hE' : ∀ ν e, U.ExpandsAt e j' (σ' ν) (f' ν))
    (hrel : ∀ (Z : Scheme.{0}) (r : Z ⟶ G.left) (z : Z) (J), Good U.LG.L z J →
      ∑ ν, constVal (r ≫ G.hom) z (ρ ν) * (sval (σ ν) (r ≫ E.aG.left) z J * sval (σ' ν) r z J) = 0)
    (g g' : GtPtF D.toPre F) (hg : E.Act g g') (w : Frm D.toPre F j g'.b) (w' : Frm D.toPre F j' g.b)
    (hw : w.IsGen) (hw' : w'.IsGen) (x x' : N → D.toPre.X → F)
    (hx : ∀ ν χ, IsCoefB j g' w χ (f ν χ) (x ν χ)) (hx' : ∀ ν χ, IsCoefB j' g w' χ (f' ν χ) (x' ν χ))
    (α : D.toPre.X) :
    SumF I F (fun p : {p : D.toPre.X × D.toPre.X // E.h p.1 + p.2 = α} =>
      ∑ ν, algebraMap (FractionRing R) F (algebraMap R (FractionRing R) (ρ ν)) * (x ν p.1.1 * x' ν p.1.2)) 0 := by
  choose n hn using fun (ν : N) (α : D.toPre.X) (p : {p : D.toPre.X × D.toPre.X // E.h p.1 + p.2 = α}) =>
    exists_mix D.toPre E.aB j j' p.1.1 (E.h p.1.1) p.1.2 α p.2 (E.u p.1.1) (E.u_norm p.1.1).1 (f ν p.1.1) (f' ν p.1.2)
  let m : ∀ α, {p : D.toPre.X × D.toPre.X // E.h p.1 + p.2 = α} →
      SecOver D.toPre.P.A.hom (LB.LinComb D.toPre.P.L (mixφ D.toPre E.aB α) (mixε j j')) := fun α p =>
    ∑ ν, ρ ν • (show SecOver D.toPre.P.A.hom _ from n ν α p)
  have hm : ∀ α p (Z : Scheme.{0}) (r : Z ⟶ D.toPre.P.A.left) (z : Z) (J), Good D.toPre.P.L z J →
      sval (m α p) r z J = ∑ ν, constVal (r ≫ D.toPre.P.A.hom) z (ρ ν) *
        (sval (f ν p.1.1) (r ≫ E.aB.left) z J * sval (f' ν p.1.2) r z J *
          (val (E.u p.1.1) r z J * val (cubB D.toPre (E.h p.1.1) p.1.2) r z J).val) := fun α p Z r z J hJ =>
    (sval_sum' (π := D.toPre.P.A.hom) hJ _ _ _).trans (Finset.sum_congr rfl fun ν _ =>
      (sval_smul' (π := D.toPre.P.A.hom) hJ _ _ _).trans (congrArg _ (hn ν α p Z r z J hJ)))
  obtain ⟨τ, hτ, hv⟩ := exists_frame E.aB α g hg.1 w w' hw hw'
  refine GlobalTheory.T.adicSum_sections_of_finite_sums_on_thickenings hL R I hR D F _ (mixφ D.toPre E.aB α) (mixε j j') _ (m α)
    (0 : SecOver D.toPre.P.A.hom _) (fun e => ?_) g.b τ hτ _ 0 fun z J hJ => ⟨fun p => ?_, ?_⟩
  · obtain ⟨S, hS⟩ := level E j j' e ρ σ σ' f f' (fun ν => hE ν e) (fun ν => hE' ν e) hrel m hm α
    exact ⟨S, fun Z r z J hJ => ⟨(hS Z r z J hJ).1,
      (sval_zero' (π := D.toPre.P.A.hom) hJ _).trans (hS Z r z J hJ).2.symm⟩⟩
  · obtain ⟨⟨χ, δ⟩, rfl⟩ := p
    rw [hm _ _ _ _ z J hJ, CoefBasic.cst_eq, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ν _ => ?_
    have c₁ : constVal (g.b.left ≫ D.toPre.P.A.hom) z (ρ ν) =
        CoefBasic.cstH z (algebraMap (FractionRing R) F (algebraMap R (FractionRing R) (ρ ν))) := by
      refine Eq.trans ?_ (CoefBasic.cst_eq z _)
      rw [Over.w g.b]
      refine (constVal_specMap (jFK (R := R) F) _ z _).trans ?_
      exact (congrArg (fun q => constVal q z _) (Category.id_comp _).symm).trans (constVal_specMap (𝟙 _) _ z _)
    have c₂ : val (cubB D.toPre (E.h χ) δ) g.b.left z J =
        th D.toPre z J (cP D.toPre _ (E.h χ)) (cP D.toPre _ δ) g.b := by
      refine (val_cub D.toPre.cub g.b hJ _ _ _).trans ?_
      rw [comp_cP, comp_cP, Category.comp_id]
    have c₃ := gt_mul (𝟙 (TF (R := R) F)) hJ g (E.h χ) δ
    have c₄ := hx ν χ z J hJ
    have c₅ := hx' ν δ z J hJ
    have c₆ : g.b.left ≫ E.aB.left = g'.b.left := (congrArg (fun q => q.left) hg.1).symm
    rw [Category.id_comp, Over.id_left] at c₃
    rw [hg.2 χ z J hJ, CoefBasic.cst_eq] at c₄
    rw [CoefBasic.cst_eq] at c₅
    rw [c₁, c₂, c₆, hv z J hJ, map_mul, map_mul, eq_comm, Units.val_mul, ← _root_.mul_assoc, Units.mul_inv_eq_iff_eq_mul]
    have c₇ := congrArg Units.val c₃
    simp only [Units.val_mul, Units.val_pow_eq_pow_val] at c₄ c₅ c₇ ⊢
    have c₈ := congrArg₂ (· * ·) c₄ c₅
    linear_combination CoefBasic.cstH z (algebraMap (FractionRing R) F (algebraMap R (FractionRing R) (ρ ν))) * c₈ -
      CoefBasic.cstH z (algebraMap (FractionRing R) F (algebraMap R (FractionRing R) (ρ ν))) *
        sval (f ν χ) g'.b.left z J * sval (f' ν δ) g.b.left z J * (val (E.u χ) g.b.left z J).val *
        (val w (𝟙 _) z J).val * (val w' (𝟙 _) z J).val * c₇
  · rw [CoefBasic.cst_eq, map_zero, zero_mul]
    exact sval_zero' (π := D.toPre.P.A.hom) hJ _
end GlobalTheory.UT.MixedConv
