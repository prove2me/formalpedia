-- Prove2me | solution 1 for GlobalTheory.SharpShape.exists_affine_of_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:30:38.038826+00:00
-- url     : https://prove2.me/submissions/cfd0de73-cc78-4c1f-85f1-99567f825c20

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_2c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BiadditiveOfTrivAxesStatement
import Definitions.hex_eb.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitutionStatement
import Definitions.hex_38.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleFormBundlePowerOfPosDefStatement
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_94.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqOfIsMinInClassTwoOfSameClassFour
import Definitions.hex_a0.hex_20.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoIffBijectiveOverAlgClosed
import Definitions.hex_ea.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EighthPowerShapeDependsOnlyOnMatrices
import Theorems.hex_fc.hex_db.Thm_GlobalTheory_AbLaw_Seesaw_exists_mem
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_18.hex_5c.Thm_GlobalTheory_Cartier_IsRegularSec_secPow
import Theorems.hex_b1.hex_04.Thm_GlobalTheory_CechPic_cls_div
import Theorems.hex_a1.hex_d0.Thm_GlobalTheory_CechPic_cls_lbPow
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_c2.hex_8f.Thm_GlobalTheory_IsAmpleLB_exists_isGenerated_pow
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_7f.hex_00.Thm_GlobalTheory_ProjSpace_IsCoordFamily_exists_mem
import Theorems.hex_78.hex_b3.Thm_GlobalTheory_exists_sec_nonzeroLocus_eq_of_lbIso
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
import Theorems.hex_90.hex_c0.Thm_GlobalTheory_nonzeroLocus_inf_chart
import Theorems.hex_7a.hex_87.Thm_GlobalTheory_nonzeroLocus_secPow
import Theorems.hex_a5.hex_2f.Thm_GlobalTheory_nonzeroLocus_secPowPull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_51.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_div
import Theorems.hex_7b.hex_1d.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_triv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.SharpShape
open GlobalTheory.CechPic GlobalTheory.ClassMin
namespace GlobalTheory.SharpShape
theorem _root_.solution {X Y Z : Scheme.{0}} (hF : IsField Γ(Y, ⊤)) (y : Y) (f : Y ⟶ X) (e : Y ⟶ Z)
    {M : LB X} {D : LB Z} (hM : IsAmpleLB M) (hD : IsAmpleLB D) (m : ℕ)
    (h : pull f (cls M hM.isLB) + m • pull e (cls D hD.isLB) = 0) :
    ∃ V : X.Opens, IsAffineOpen V ∧ f ⁻¹ᵁ V = ⊤ := by
  obtain ⟨n, hn, hg⟩ := hD.exists_isGenerated_pow
  obtain ⟨N, hN, s, hs, ha⟩ := hM.exists_affine (f y)
  refine ⟨_, ha, ?_⟩
  have hG := (hg.pull e).pow (N * m)
  obtain ⟨τ, hτ⟩ := hG.exists_mem y
  have hA : (lbPow (M.pull f) (N * n)).IsLB := isLB_lbPow (pull_isLB hM.isLB f) _
  have hs' : Out.nonzeroLocus (secPowPull (secPow s n) f) = f ⁻¹ᵁ Out.nonzeroLocus s := by
    rw [nonzeroLocus_secPowPull, nonzeroLocus_secPow _ hn]
  have hdiv := LB.isLB_div (LB.isLB_triv Y) hA
  have iso : LBIso (LB.div (LB.triv Y) (lbPow (M.pull f) (N * n))) (lbPow ((lbPow D n).pull e) (N * m)) := by
    rw [← cls_eq_iff hdiv hG.isLB, cls_div (LB.isLB_triv Y) hA, cls_lbPow (pull_isLB hM.isLB f),
      cls_lbPow (hg.pull e).isLB, cls_pull hM.isLB, cls_pull hg.isLB, cls_lbPow hD.isLB, map_nsmul,
      eq_neg_of_add_eq_zero_left h]
    show (0 : Pic Y) - _ = _
    rw [zero_sub, smul_neg, neg_neg, smul_smul, smul_smul]
    congr 1
    ring
  obtain ⟨τ', hτ'⟩ := exists_sec_nonzeroLocus_eq_of_lbIso hdiv hG.isLB iso τ
  obtain ⟨u, hu⟩ := exists_sec_nonzeroLocus_eq_inf_div hA (LB.isLB_triv Y) τ' (secPowPull (secPow s n) f)
  rw [hτ', hs'] at hu
  have e₁ : Out.nonzeroLocus u = Y.basicOpen (U := ⊤) (u.f PUnit.unit) :=
    (inf_top_eq _).symm.trans (nonzeroLocus_inf_chart u PUnit.unit)
  have hy : y ∈ Y.basicOpen (U := ⊤) (u.f PUnit.unit) := e₁.le (hu.ge ⟨hτ, hs⟩)
  have h0 : (u.f PUnit.unit : Γ(Y, ⊤)) ≠ 0 := fun h0 => by
    rw [h0] at hy
    exact (Y.basicOpen_zero ⊤).le hy
  obtain ⟨d, hd⟩ := hF.mul_inv_cancel h0
  have ht : Y.basicOpen (U := ⊤) (u.f PUnit.unit) = ⊤ := Y.basicOpen_of_isUnit (IsUnit.of_mul_eq_one d hd)
  exact top_le_iff.1 ((e₁.trans ht).ge.trans (hu.le.trans inf_le_right))
end GlobalTheory.SharpShape
