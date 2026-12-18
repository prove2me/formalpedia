-- Prove2me | solution 1 for UpperTheory.Lit.Bur.separate_of_burGapPos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:30:53.048983+00:00
-- url     : https://prove2.me/submissions/3eb597f9-6422-4889-b6ee-b80529821d39

import Mathlib
import Definitions.hex_34.hex_29.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_BurGapOfHyp
import Definitions.hex_7d.hex_bc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_GapArith
import Definitions.hex_3d.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeparationLineOfBessel
import Definitions.hex_41.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsBesselFrameOfBesselDatumRealPlaceStatement
import Definitions.hex_39.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StandardCharTraceSingleRealPlaceStatement
import Definitions.hex_92.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselCharacterRealPlaceUnipotentEqTraceStatement
import Definitions.hex_28.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TopLineFromSeparation
import Definitions.hex_3b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FactorisationFromTopLine
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_38.hex_16.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_SepGap
import Theorems.hex_fa.hex_a9.Thm_UpperTheory_Lit_Bur_factor_gap
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_8b.hex_0d.Thm_Formalism_L2_Th1_A_CubeR_lift
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_38.hex_bd.Thm_GlobalTheory_SepRows_offQ_of_sizeRows
import Theorems.hex_2b.hex_19.Thm_GlobalTheory_SignedHC_InCoset_lift
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur
namespace UpperTheory.Lit.Bur
theorem _root_.solution (hB : BurGapPos) (hCT : CoefTensor) (hTS : TopSep) (hT : RowTower) :
    SizeGap → GoodRows → RowConv → WeakSep → GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup.FunctionalsSeparate := by
  intro hS hG hC hW ε CF hCF
  obtain ⟨x₁, hx₁⟩ := hS ε
  obtain ⟨x₂, hx₂⟩ := hW ε CF hCF
  refine ⟨max x₁ x₂, ?_⟩
  intro D large₂ he hx hsz _ Γ _ _ Pl0 T A Ks _ _ _ R hL _ G W hO M hM w hw
  have hSz : GlobalTheory.IndefiniteRowSideFullHecke.CuspAlongSmoothLifts.Sizes D := hx₁ D large₂ he (le_of_max_le_left hx) hsz
  have hQ : OffQ D := offQ_of_sizeRows hsz
  have hm : 0 < D.R.m := by have := hsz.2.2.2.1; omega
  let M₀ : DSModel (Yc D 0) (parB (Ptw D) 0) := R.MY 0
  have hc : cart M₀ = W.cart (.grid 0 0) := (eq_of_heq (hO.cartY 0 hm)).symm
  have hWS := hx₂ D large₂ he (le_of_max_le_right hx) hsz T R.toLevCh A.μ0 hL G W M hM M₀ hc
  obtain ⟨a, ha⟩ := factor_gap hB hCT hTS hT D large₂ hsz hQ hSz T R.toLevCh A.μ0 hL ⟨1, CF, large₂.sc.b⟩ rfl G W M hM M₀ hc w
  have hCo := hC D hQ hSz T R.toLevCh A.μ0 hL ⟨1, CF, large₂.sc.b⟩ rfl G W M hM M₀ hc
  have hrow : ∀ t ∈ R.EEat R.triv, PiTensorProduct.lift t ∈ Rows R.toLevCh W.θ M₀ := by
    intro t ht
    rw [hO.θ]
    exact hG D Γ Pl0 T A Ks R hL t ht
  have hlift : ∀ t : Mult.MMap (R.MY 0), t ≠ 0 → PiTensorProduct.lift t ≠ 0 := fun t hne h =>
    hne (PiTensorProduct.lift.injective (h.trans (map_zero _).symm))
  by_cases h0 : ∃ t ∈ R.EEat R.triv, t ≠ 0
  · obtain ⟨t₀, ht₀, hne⟩ := h0
    obtain ⟨ρ₀, ξ₀, Ψ₀, hΨ₀, Φ₀, hf₀⟩ := hWS _ (hrow t₀ ht₀) (hlift t₀ hne) w hw
    obtain ⟨l₀, hl₀⟩ := ha _ (hrow t₀ ht₀) Ψ₀ hΨ₀ Φ₀
    have ha0 : a ρ₀ ξ₀ ≠ 0 := fun h => hf₀ (by rw [hl₀, h, zero_mul])
    refine ⟨ρ₀, ξ₀, fun t ht htne => ?_⟩
    obtain ⟨ρ, ξ, Ψ, hΨ, Φ, hf⟩ := hWS _ (hrow t ht) (hlift t htne) w hw
    obtain ⟨l, hl⟩ := ha _ (hrow t ht) Ψ hΨ Φ
    have hl' : l ≠ 0 := fun h => hf (by rw [hl, h, mul_zero])
    refine ⟨Ψ, hΨ, Φ, hCo _ (hrow t ht) w ρ₀ ξ₀ Ψ hΨ Φ, ?_⟩
    intro h
    exact mul_ne_zero ha0 hl' ((hl ρ₀ ξ₀).symm.trans h)
  · push_neg at h0
    exact ⟨Classical.arbitrary _, 0, fun t ht htne => absurd (h0 t ht) htne⟩
end UpperTheory.Lit.Bur
