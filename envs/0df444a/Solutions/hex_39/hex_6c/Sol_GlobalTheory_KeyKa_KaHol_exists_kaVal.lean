-- Prove2me | solution 1 for GlobalTheory.KeyKa.KaHol.exists_kaVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:06:23.026832+00:00
-- url     : https://prove2.me/submissions/7add9eed-dc30-4998-bc5c-12e2aea09807

import Mathlib
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_LevBasis
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_12.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsIntegralOfIsAbelianSchemeField
import Definitions.hex_9d.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsLevBasisReal
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DifferentiableOnCoordOfLinearIndependent
import Definitions.hex_2b.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SimpleZerosMoveHolomorphically
import Definitions.hex_2e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_UnifValueJacZeros
import Definitions.hex_bf.hex_38.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KosBlockMulKosD
import Definitions.hex_d1.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KaFormHomogeneous
import Definitions.hex_51.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsDifferentiableOnTorsSq
import Definitions.hex_81.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubmatrixMulOfVanish
import Definitions.hex_f3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SignInsert
import Definitions.hex_d9.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LineBundlePowSectionsEqThetaLevelStatement
import Definitions.hex_a1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHolomorphicThetaOfLevelBasisStatement
import Definitions.hex_82.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKoszulTorsionTransversalSplitZerosStatement
import Definitions.hex_9d.hex_66.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSquareDeterminantComparisonIsAlgClosedStatement
import Definitions.hex_99.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KoszulInvariantLocallyHolomorphicPeriodMatrix
import Theorems.hex_c0.hex_ff.Thm_GlobalTheory_KeyKa_KaHol_det_scale_ne_zero
import Theorems.hex_db.hex_a1.Thm_GlobalTheory_KeyKa_KaHol_exists_chart
import Theorems.hex_80.hex_39.Thm_GlobalTheory_KeyKa_KaHol_etZ_of_simpleZeros
import Theorems.hex_6b.hex_45.Thm_GlobalTheory_KeyKa_KaHol_coe_kaForm
import Theorems.hex_7f.hex_c1.Thm_GlobalTheory_KeyKa_KaHol_kaForm_frame
import Theorems.hex_45.hex_9e.Thm_GlobalTheory_KeyKa_KaHol_exists_degree
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_4b.hex_11.Thm_GlobalTheory_PowUnif_exists_chart
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_df.hex_85.Thm_GlobalTheory_PullHermitian_exists_chart
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_85.hex_d8.Thm_GlobalTheory_T_lineBundlePow_sections_eq_theta_level
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_1b.hex_a4.Thm_GlobalTheory_unif_value_jac_zeros
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.KeyKa GlobalTheory.KeyKa.KaHol
namespace GlobalTheory.KeyKa.KaHol
theorem _root_.solution (laws : Out.Laws) (hT : ThetaUnifAV) {g n l l' : ℕ} {al : ℕ → Matrix (Fin 4) (Fin 4) ℤ}
    {a b : Fin g → ℂ} (hab : charHalf g a b) (hadm : admitted g n l l' al) {τ : Matrix (Fin g) (Fin g) ℂ}
    (x : KeyIn ℂ) (h : x.P.g = g) (u : HolUnif x.P.A x.P.L g) (hW : Wit x h u τ a b)
    {F : Fin g → (Fin g → ℂ) → ℂ} (hF : ∀ i, IsLevel τ a b n (F i)) {z : Fin (g.factorial * n ^ g) → Fin g → ℂ}
    (hz : SimpleZeros τ F z)
    (Th : ∀ j, Fin ((l - j * n) ^ g) → (Fin g → ℂ) → ℂ) (hTh : ∀ j ≤ g, LevB τ a b (l - j * n) (Th j))
    (m) (hm : AnMul (N := fun j => (l - j * n) ^ g) F Th m) (lam : ℕ → ℂ)
    (hlam : ∀ j ≤ g, ∀ (bs : Fin ((l - j * n) ^ x.P.g) → RR x (l - j * n)) (la : ℂˣ),
      (∀ k, FnPw x u (bs k) (Th j (k.cast (by rw [h])))) → IsSquareDeterminantComparison x (l - j * n) (al (l - j * n)) bs la →
      (la : ℂ) = lam j)
    (Th' : ∀ j, Fin ((l' - j * n) ^ g) → (Fin g → ℂ) → ℂ) (hTh' : ∀ j ≤ g, LevB τ a b (l' - j * n) (Th' j))
    (m') (hm' : AnMul (N := fun j => (l' - j * n) ^ g) F Th' m') (lam' : ℕ → ℂ)
    (hlam' : ∀ j ≤ g, ∀ (bs : Fin ((l' - j * n) ^ x.P.g) → RR x (l' - j * n)) (la : ℂˣ),
      (∀ k, FnPw x u (bs k) (Th' j (k.cast (by rw [h])))) → IsSquareDeterminantComparison x (l' - j * n) (al (l' - j * n)) bs la →
      (la : ℂ) = lam' j) :
    ∃ (s : Fin x.P.g → RR x n) (κ : ℂˣ) (t t' : ℂ), KaVal x n l l' al s κ ∧
      TorsSq kdeg (kosD (N := fun j => (l - j * n) ^ g) m (evAn (N := fun j => (l - j * n) ^ g) Th z)) t ∧
      TorsSq kdeg (kosD (N := fun j => (l' - j * n) ^ g) m' (evAn (N := fun j => (l' - j * n) ^ g) Th' z)) t' ∧
      (∀ j ≤ g, lam j ≠ 0 ∧ lam' j ≠ 0) ∧ (κ : ℂ) = formC g n l l' t t' lam lam' (jacAn F z) := by
  subst h
  obtain ⟨hn, hl, hl', hal⟩ := hadm
  choose s hs using fun i => ((GlobalTheory.T.lineBundlePow_sections_eq_theta_level hT _ x rfl u τ a b n hab hW).2 _ (hF i)).exists
  choose ch hch using fun e => exists_chart x u (z e)
  have hE := etZ_of_simpleZeros x u hT hW (fun i => ⟨(hF i).1, hs i⟩) hz hch
  have hU : (∏ e, u.fr (ch e) (z e)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun e _ => u.fr_ne _ _ (hch e)
  have hJ : jacAn F z ≠ 0 := Finset.prod_ne_zero_iff.2 fun e _ => (det_scale_ne_zero _).2 (hz.2.1 e)
  obtain ⟨bs, t, la, h1, h2, h3, h4⟩ := exists_degree x u laws hT hab hW (by omega) hl al hal
    (fun i => ⟨hF i, hs i⟩) hE Th hTh m hm lam hlam (Units.mk0 _ hU) rfl
  obtain ⟨bs', t', la', h1', h2', h3', h4'⟩ := exists_degree x u laws hT hab hW (by omega) (hl.trans hl') al hal
    (fun i => ⟨hF i, hs i⟩) hE Th' hTh' m' hm' lam' hlam' (Units.mk0 _ hU) rfl
  refine ⟨s, _, t, t', ⟨_, ch, bs, bs', _, _, Units.mk0 _ hJ * Units.mk0 _ hU ^ (x.P.g * n), la, la', hE, ?_, h1, h1',
    h3, h3', rfl⟩, h4, h4', fun j hj => ⟨h2 j hj ▸ (la j).ne_zero, h2' j hj ▸ (la' j).ne_zero⟩, ?_⟩
  · simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0]
    rw [jacAn, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [(unif_value_jac_zeros hT _ x rfl u τ a b n s F (z e) (ch e) hW (fun i => ⟨(hF i).1, hs i⟩) (hch e)).2.1
      (hz.1 e), mul_comm]
    rfl
  · rw [kaForm_frame hl hl', coe_kaForm _ _ _ _ _ _ _ _ _ lam lam' h2 h2']
    rfl
end GlobalTheory.KeyKa.KaHol
