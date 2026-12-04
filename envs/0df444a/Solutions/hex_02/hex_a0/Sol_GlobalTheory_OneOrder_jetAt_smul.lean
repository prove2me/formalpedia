-- Prove2me | solution 1 for GlobalTheory.OneOrder.jetAt_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:19:57.446166+00:00
-- url     : https://prove2.me/submissions/ecb8dce6-4499-4fa4-87ab-d1815fd53d73

import Mathlib
import Definitions.hex_4b.hex_95.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GCorCut
import Definitions.hex_76.hex_c8.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_HarmInvA
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThProps
import Definitions.hex_39.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AlphaFormHarmonicValueAtFramedPoint
import Definitions.hex_2f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HarmonicValueConnectionIntegralChart
import Definitions.hex_58.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TranslateThetaFrameGermEqUnitMulBoxProduct
import Definitions.hex_7a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_OneColumnTranslateSectionRootOfUnityMul
import Definitions.hex_a7.hex_83.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaRuleValueIntegralFramedPointExtensionField
import Definitions.hex_72.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_JetDUnique
import Definitions.hex_fd.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_JetFramesDifferByUnitEachOrder
import Definitions.hex_e9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHom
import Definitions.hex_63.hex_46.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StarRingExtOfStar
import Definitions.hex_cf.hex_65.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndTop
import Definitions.hex_28.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HarmonicValueTranslateAny
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1d.hex_61.Thm_GlobalTheory_ExpansionValueZero_cst_comp
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_f2.hex_25.Thm_GlobalTheory_GermBasic_gf_ext
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d2.hex_cb.Thm_P2M_GlobalTheory_SecTie_Comparison__symm_78cd997e8c91
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_a5.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_sval_lin
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_70.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_comp
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_62.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_ext
import Theorems.hex_b1.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.BoxTuple Formalism.MainNotions.ModuliIntegralCharts.H1.BidegreeTwoJet GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open GlobalTheory GlobalTheory.OneOrder
variable {V : Type} [CommRing V] [IsDomain V] {I : Ideal V} {D : DegData V I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing V)))} {G : Over (Sp V)} [GrpObj G] [IsCommMonObj G]
variable (U : UnifPre I D A G) {κ : Type} [Fintype κ] [DecidableEq κ]
  (F : Type) [Field F] [Algebra (FractionRing V) F] [Algebra V F]
namespace GlobalTheory.OneOrder
theorem _root_.solution (m : ℕ) (x : overAt (𝟙 (Sp V)) (Jet V κ m) ⟶ G)
    (τ : LB.Gen (LB.LinComb U.LG.L (Y := Sp (Jet V κ m)) (K := Fin 1) (fun _ => x.left) (fun _ => (1 : ℤ))))
    (q : ℕ) (σ σ' : U.SecGF F q) (c : F) (a a' : Jet F κ m)
    (hσ : ∀ jj, σ'.f jj = resTop _ (scal (CartesianMonoidalCategory.fst (TFK (R := V) F)
      ((Over.pullback (jK V)).obj G)).left c) * σ.f jj)
    (h : JetAt U m x τ F q σ a) (h' : JetAt U m x τ F q σ' a') : a' = algebraMap F _ c * a := by
  have hL := U.LG.isLB
  obtain ⟨z, a₁, a₂, ha⟩ := h
  obtain ⟨b, b₁, b₂, hb⟩ := h'
  obtain rfl : z = b := GermBasic.gf_ext (a₁.trans b₁.symm) (a₂.trans b₂.symm)
  refine H1.cst_ext fun y => ?_
  obtain ⟨J, hJ, -⟩ := exists_good U.LG.L hL y (K := PEmpty) PEmpty.elim PEmpty.elim (fun k => k.elim) (fun k => k.elim)
  have e := SectionScalarValuation.sval_lin (fun _ : Fin 1 => scal (CartesianMonoidalCategory.fst (TFK (R := V) F)
      ((Over.pullback (jK V)).obj G)).left c) (fun _ => σ) (s := σ') (fun jj => by rw [Fin.sum_univ_one]; exact hσ jj) z y hJ
  rw [Fin.sum_univ_one, ha y J hJ, hb y J hJ, ← _root_.mul_assoc] at e
  refine ((Units.mul_left_inj _).1 e).trans (Eq.trans ?_ (H1.cst_mul _ _ _ _).symm)
  refine congrArg₂ (· * ·) ?_ rfl
  refine (gs_pull z _ y ⊤ trivial _).trans ?_
  rw [a₁, ← ExpansionValueZero.cst_comp, Category.id_comp]
  rfl
end GlobalTheory.OneOrder
