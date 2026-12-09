-- Prove2me | solution 1 for GlobalTheory.SecondBaseChar.ychar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T18:43:03.60447+00:00
-- url     : https://prove2.me/submissions/438cae7f-c818-4721-bc0e-cc6cf0f8bb74

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_b0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartTraceCharacterIdempotentInverseDiffere
import Definitions.hex_70.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfMem
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Definitions.hex_d2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentSumAuxiliaryPlaces
import Definitions.hex_9d.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselSecondBasePointCharacterTrivialDepthLattic
import Theorems.hex_7c.hex_c7.Thm_GlobalTheory_SecondBaseChar_psiE_eq_one
import Theorems.hex_cc.hex_9e.Thm_GlobalTheory_SecondBaseChar_val_le_of_mem_inv
import Theorems.hex_53.hex_be.Thm_GlobalTheory_SecondBaseChar_coef_mem_bnd
import Theorems.hex_1e.hex_1b.Thm_GlobalTheory_SecondBaseChar_latO_le
import Theorems.hex_60.hex_8b.Thm_GlobalTheory_SecondBaseChar_coe_ne
import Theorems.hex_fb.hex_a9.Thm_GlobalTheory_SecondBaseChar_ideals_ne
import Theorems.hex_bd.hex_bc.Thm_GlobalTheory_SecondBaseChar_homLat_le
import Theorems.hex_b9.hex_16.Thm_GlobalTheory_SecondBaseChar_mul_mem_inv
import Theorems.hex_cf.hex_06.Thm_GlobalTheory_SecondBaseChar_exists_modul
import Theorems.hex_f5.hex_d1.Thm_GlobalTheory_SecondBaseChar_exists_AA
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_db.hex_b7.Thm_Formalism_IndefR_Fin_factPrincipalDatum
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_21.Thm_Formalism_L2_Pj_dual_eq
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_4f.hex_8d.Thm_Formalism_NormUnitaryCountingLemmas_Final_n1
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_d5.hex_c0.Thm_GlobalTheory_ChiGrid_Places_modul_ne_bot
import Theorems.hex_32.hex_ac.Thm_GlobalTheory_EX_Scales_mem_univ
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_4d.hex_bb.Thm_GlobalTheory_GridIdem_exists_idempotentSum_auxiliaryPlaces
import Theorems.hex_ac.hex_d9.Thm_GlobalTheory_MixPer_ratV_mulVec
import Theorems.hex_45.hex_c3.Thm_GlobalTheory_MixPer_symplO_yZero
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_92.hex_9c.Thm_P2M_GlobalTheory_FunObj_Comparison__cpt_idemSum_449d7de10902
import Theorems.hex_6e.hex_ef.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_Base0_bnd
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
noncomputable section
open GlobalTheory GlobalTheory.SecondBaseChar
open GlobalTheory.StdFrames (cpt)
variable {D : D7}
variable {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
set_option maxHeartbeats 1000000
namespace GlobalTheory.SecondBaseChar
theorem _root_.solution : OnStd fun {D} _ _ {sc} {G} W F => ∀ ρ (h : 2 * ρ + 2 ≤ D.R.m), ∀ u ∈ latRow G (2 * ρ + 1), W.ψ (symplO (F.V₀ ρ) (G.V (.grid (2 * ρ + 1) 0)) ((F.dJ ρ h).incAdj (F.V₀ ρ) (yBF F ρ h)) ((F.dJ ρ h).incX (F.V₀ ρ) ((F.dJ ρ h).pX ⬝ (u ⬝ (F.dB ρ h).j0)))) = 1 := by
  intro D hq T L μ₀ hL sc G W M _ F hF ρ h u hu
  refine (congrArg W.ψ (symplO_yZero (F.dJ ρ h) _ _)).trans ?_
  change psiE W.ψ _ = 1
  rcases Nat.eq_zero_or_pos ρ with rfl | hρ
  · rw [dotProduct, Finset.sum_of_isEmpty, psiE_zero]
  let i : Fin ρ := ⟨ρ - 1, by omega⟩
  have hi : i.1 + 1 = ρ := by change ρ - 1 + 1 = ρ; omega
  set r := (F.dJ ρ h).qX i with hr
  set z := (F.dB ρ h).i₀ *ᵥ vecB (F.oB ρ h) (F.ζ (ρ + 1)) with hz
  have e : ell D ρ ⬝ᵥ ((F.dJ ρ h).pX ⬝ (u ⬝ (F.dB ρ h).j0)) *ᵥ ratV (vecB (F.oB ρ h) (F.ζ (ρ + 1))) =
      ratV r ⬝ᵥ (show Mx D _ _ from u) *ᵥ ratV z := by
    rw [hz, ratV_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct, Finset.sum_eq_single i]
    · rw [ell, if_pos hi, one_mul]; rfl
    · intro j _ hj
      rw [ell, if_neg fun e => hj (Fin.ext (by omega)), zero_mul]
    · exact fun h => absurd (Finset.mem_univ i) h
  rw [e]
  obtain ⟨n0, n1, n2⟩ := ideals_ne D
  have n3 := coe_ne (G.pl.modul_ne_bot sc)
  have hJ : GlobalTheory.IdeleAA.Dual D = _ := (Formalism.L2.Pj.dual_eq Formalism.IndefR.Fin.factPrincipalDatum D).symm
  have hne : GlobalTheory.IdeleAA.Dual D ≠ 0 := FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
  have hle := homLat_le hF ρ h i hi
  have hS : IsSelfDualC _ (G.Λ (.grid (2 * ρ + 1 + 1) 0)) :=
    (G.sp.V_is (2 * ρ + 1 + 1) 0 (by omega) h (by omega)).sd
  have b1 : ratV r ⬝ᵥ (show Mx D _ _ from u) *ᵥ ratV z ∈
      bnd (GlobalTheory.IdeleAA.Dual D * ((G.modul : Ideal (𝓞 D.host.E)) : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E)⁻¹) := by
    refine coef_mem_bnd r z _ le_rfl (latO_le hS (fun a ha x hx => ?_) hu.1)
    have h1 := FractionalIdeal.mul_mem_mul ha (hle hx)
    change _ ∈ (_ : FractionalIdeal _ _)
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, hJ]
    convert h1 using 1
    rw [Places.stAbar]; ring
  obtain ⟨ε, hε⟩ := GlobalTheory.GridIdem.exists_idempotentSum_auxiliaryPlaces D T L G.pl
  have b2 : ε * (ratV r ⬝ᵥ (show Mx D _ _ from u) *ᵥ ratV z) ∈ bnd (GlobalTheory.IdeleAA.Dual D * D.host.AA⁻¹) := by
    have h1 := coef_mem_bnd r z (GlobalTheory.IdeleAA.Dual D * D.host.AA⁻¹) (Submodule.smul_le.2 fun a ha x hx => ?_) (hu.2 ε hε)
    · rwa [smul_mulVec, dotProduct_smul, smul_eq_mul] at h1
    have h1 := FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_coeIdeal_of_mem (𝓞 D.host.E)⁰ ha) (hle hx)
    change _ ∈ (_ : FractionalIdeal _ _)
    rw [smul_mulVec, dotProduct_smul, Algebra.smul_def, hJ]
    convert h1 using 1
    rw [Places.stAbar]; field_simp
  refine psiE_eq_one W.ψ_std b1.1 fun d hd Q => ?_
  by_cases hQ : Q ∈ G.pl.W0
  · obtain ⟨c, hc, hcQ⟩ := exists_AA hL hq G hQ
    have h1 := b2.2 Q d fun s hs => val_le_of_mem_inv Q hc hcQ (mul_mem_inv hne hd hs)
    rwa [mul_left_comm, RingHom.map_mul, RingHom.map_mul, (Comparison₂.cpt_idemSum hε).2.1 Q hQ, one_mul] at h1
  · obtain ⟨c, hc, hcQ⟩ := exists_modul G hQ
    exact b1.2 Q d fun s hs =>
      val_le_of_mem_inv Q (FractionalIdeal.mem_coeIdeal_of_mem (𝓞 D.host.E)⁰ hc) hcQ (mul_mem_inv hne hd hs)
end GlobalTheory.SecondBaseChar
