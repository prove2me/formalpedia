-- Prove2me | solution 1 for GlobalTheory.ReadingNorm.norm_jTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:41:17.707053+00:00
-- url     : https://prove2.me/submissions/b0c550eb-2251-4374-a018-578a82aab8f1

import Mathlib
import Definitions.hex_92.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JEvExists
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_19.hex_17.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecCond
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_c7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_VolPairExAndFinVol
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_c9.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIntegralMulRight
import Definitions.hex_92.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuotMeasureEqSmul
import Theorems.hex_95.hex_cc.Thm_GlobalTheory_ReadingNorm_prod_dimK
import Theorems.hex_cb.hex_66.Thm_GlobalTheory_ReadingNorm_integral_phiC
import Theorems.hex_0d.hex_74.Thm_GlobalTheory_ReadingNorm_normSq_eq
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_4b.hex_eb.Thm_Formalism_IndefR_FWT_base_embedding_good
import Theorems.hex_e5.hex_eb.Thm_Formalism_IndefR_FWT_res_embLL
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d0.hex_b9.Thm_GlobalTheory_MultMem_mem_mult_iff
import Theorems.hex_2f.hex_51.Thm_P2M_Formalism_L2_Pj_Core_good____3631603990cf
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Pj Formalism.IndefR.FWT ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RealGeo
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ReadingNorm
variable {D : D7}
namespace GlobalTheory.ReadingNorm
theorem _root_.solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T0 : Type) (A : FamIn D.what₂.LL G Pl0 T0 D.R.m) (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F) (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec) (h : LawsCore T.toCore), DV.KapDef D → PreChar R → TieIn T R κ v₀ → JEvExists T R κ v₀ → ∀ (i : Fin D.R.m) (f : Cu T κ i), ‖jTop T R κ v₀ i (sg0 D A) f‖ = Real.sqrt ((R.νW i (R.fdW i)).toReal * Formalism.L2.Geo.dimKap D ((i : ℕ) + 1)) * h.Nl ((i : ℕ) + 1) (κ i) T.σ₀ (f : T.R ((i : ℕ) + 1)) := by
  intro D G _ _ Pl0 T0 A T _ R κ v₀ h hK hR ht hj i f
  have hpin : T.Q.PinField := ht.laws.pins.2.2.1
  have e0 : sg0 D A = D.what₂.embLL := sgAt_mk _ R.hv0
  have hg := base_embedding_good T R ht.alg hpin
  have hV := ht.laws.spaceW _ (inR i) _ hg
  have hσ : res T (sg0 D A) = goodOf T.Q.c T.σ₀ := by
    rw [goodOf, if_pos T.good_σ₀, e0, res_embLL T ht.alg hpin]
  have hev := jTop_good T R κ v₀ hg hV (hj i _ hg hV) f
  obtain ⟨-, hr, hip⟩ := hR.models.HW i (sg0 D A)
  have hm : (R.HW i (sg0 D A)).e (jTop T R κ v₀ i (sg0 D A) f) ∈ R.Wall i (sg0 D A) := hr ▸ ⟨_, rfl⟩
  have ha := ((GlobalTheory.MultMem.mem_mult_iff _ _ _ _ _ _ _ _).1 hm).aut (v₀ i (sg0 D A))
  have h1 := normSq_eq (R.HW i (sg0 D A)) hip (v₀ i _) (ht.hv₀ i _).norm (jTop T R κ v₀ i (sg0 D A) f)
  unfold evAt at hev
  rw [hev] at ha h1
  rw [integral_phiC T ht.laws h (inR i) (κ i) hσ hV (D.sp.W_sig _) (hR.models.νW i).1.1 (hR.models.νW i).2 f ha.left,
    show (∏ ρ, ((dimK _ _ (kapAt (Wc D i) (sg0 D A) ρ) : ℚ) : ℂ)) = _ from e0 ▸ prod_dimK hK i, ← Complex.ofReal_mul,
    Complex.ofReal_inj] at h1
  have hN := (h.hNl _ (inR i) (κ i) T.σ₀).nonneg _ f.2
  rw [← Real.sqrt_sq hN, ← Real.sqrt_mul' _ (sq_nonneg _), ← Real.sqrt_sq (norm_nonneg (jTop T R κ v₀ i (sg0 D A) f)), h1]
  congr 1
  ring
end GlobalTheory.ReadingNorm
