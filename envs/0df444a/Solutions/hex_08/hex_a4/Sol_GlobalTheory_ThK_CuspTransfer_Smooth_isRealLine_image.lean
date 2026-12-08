-- Prove2me | solution 1 for GlobalTheory.ThK.CuspTransfer.Smooth.isRealLine_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T02:07:18.470012+00:00
-- url     : https://prove2.me/submissions/89d84602-e43d-46bc-aca2-8b54e70c388f

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ca.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneOrthogonalGramRestrictionStatement
import Definitions.hex_44.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConstAlong
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_b3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInd
import Definitions.hex_b1.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CcGASmoothAndRderMem
import Definitions.hex_4c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeApproximationUpwardIdele
import Definitions.hex_6c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineToGAdDerivative
import Definitions.hex_b5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedSectionZFinite
import Definitions.hex_39.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordsSecondKindFormPreservingGroup
import Definitions.hex_55.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieAlgebraVectorDecomposition
import Definitions.hex_32.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneStabilizerActionStatement
import Definitions.hex_b5.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLieAlgebraExpGeneratorsStatement
import Definitions.hex_38.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanOrbitExpEigenvectorStatement
import Definitions.hex_a5.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSignatureDiagonalisingBasisStatement
import Definitions.hex_13.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneJacobianIdentity
import Theorems.hex_d6.hex_9b.Thm_GlobalTheory_ThK_CuspTransfer_Smooth_line_fam
import Theorems.hex_36.hex_b6.Thm_GlobalTheory_ThK_CuspTransfer_Smooth_line_zero
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_9d.hex_06.Thm_GlobalTheory_AdelicU_mem_infPts
import Theorems.hex_b0.hex_86.Thm_GlobalTheory_AdelicU_mem_infPts_iff_forall
import Theorems.hex_37.hex_d0.Thm_GlobalTheory_AdelicU_projArch_embArch_ne
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_b4.hex_cf.Thm_GlobalTheory_LineDerSum_isRealLine_component
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_29.hex_62.Thm_GlobalTheory_Orb_IsSmoothRealFam_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_9d.hex_f4.Thm_GlobalTheory_SiegelSet_isRealLine_add
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
noncomputable section
open GlobalTheory.SiegelSet (IsRealLine)
open GlobalTheory.Orb (archMat IsSmoothRealFam)
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.CuspTransfer GlobalTheory.ThK.CuspTransfer.Smooth
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.ThK.CuspTransfer.Smooth
theorem _root_.solution (h : IsCMExt F E σ) {n₁ : ℕ} {J₁ : Matrix (Fin n₁) (Fin n₁) E} {P : Subgroup (GAd σ J)}
    (yy : P →* GAd σ J₁) (hc : Continuous yy) (h1 : ∀ (p : P) w, projArch σ J w p = 1 → projArch σ J₁ w (yy p) = 1)
    (h2 : ∀ p : P, (p : GAd σ J) ∈ infPts σ J → yy p ∈ infPts σ J₁) {π : ℝ → GAd σ J} (hπ : IsRealLine σ J π)
    (hP : ∀ t, π t ∈ P) : IsRealLine σ J₁ fun t => yy ⟨π t, hP t⟩ := by
  have hadd := GlobalTheory.SiegelSet.isRealLine_add F E σ h n J π hπ
  have hcont := (line_fam h hπ).2
  have h0 := line_zero h hπ
  obtain ⟨w, τ, Z, -, hγ⟩ := hπ
  convert GlobalTheory.LineDerSum.isRealLine_component h J₁ (fun t => yy ⟨π t, hP t⟩) (hc.comp (hcont.subtype_mk _))
    (by rw [← map_one yy]; exact congrArg yy (Subtype.ext h0))
    (fun s t => by rw [← map_mul]; exact congrArg yy (Subtype.ext (hadd s t))) w using 2 with t
  obtain ⟨y, e, -⟩ := hγ t
  refine GAd_ext σ J₁ (fun v => ?_) fun v => ?_
  · by_cases hv : v = w
    · subst hv
      rw [projArch_embArch_self]
    · rw [projArch_embArch_ne σ J₁ hv]
      exact h1 _ v ((congrArg _ e).trans (projArch_embArch_ne σ J hv y))
  · rw [proj_embArch]
    exact mem_infPts_iff_forall.1 (h2 _ (mem_infPts.2 ((congrArg _ e).trans (projFin_embArch σ J w y)))) v
end GlobalTheory.ThK.CuspTransfer.Smooth
