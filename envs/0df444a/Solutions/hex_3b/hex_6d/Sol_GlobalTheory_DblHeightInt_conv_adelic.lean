-- Prove2me | solution 1 for GlobalTheory.DblHeightInt.conv_adelic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:18:03.753704+00:00
-- url     : https://prove2.me/submissions/042afacd-c694-4ca3-9543-ba2c17c2de2b

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegFamConst
import Definitions.hex_84.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelEisensteinDoubled_03f092312831c73b
import Definitions.hex_25.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicHermitian_e6c9af4f652c6ec5
import Definitions.hex_75.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactAndIwasawaOf
import Definitions.hex_79.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantOfIsSkew
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_2a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeightConvReal
import Definitions.hex_39.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompositionLocalStatement
import Definitions.hex_a1.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleNormProductIntegerStatement
import Definitions.hex_5a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCountIntegrableBoundStatement
import Definitions.hex_9a.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedCountLatticeStabilizersStatement
import Definitions.hex_e4.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEmbeddingStabilizers
import Theorems.hex_d7.hex_dd.Thm_GlobalTheory_DblHeightInt_integrable_right
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_5f.hex_f0.Thm_GlobalTheory_AdelicU_matHom_injective
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling
noncomputable section
open GlobalTheory GlobalTheory.DblHeightInt
open scoped ENNReal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.DblHeightInt
theorem _root_.solution (hcm : IsCMExt F E σ) {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (hJ : IsHermND σ J)
    {Q : Matrix (Fin (n + n)) (Fin (n + n)) E} (hQ : Q = dblGram finSumFinEquiv J)
    (L : Submodule (𝓞 E) (Fin n → E)) [Submodule.IsLattice E L] {a : GL (Fin n) (AF F ⊗[F] E)}
    (ha : IsMajorantFrame σ J a) :
    Conv (HR (AF F) σ J) (HR (AF F) σ Q) (absE F E) ((KAd σ Q L a).map (matHom (AF F) σ Q)) := by
  intro i hi K hK hI μ hμ
  obtain rfl : K = KAd σ Q L a := Subgroup.ext fun g =>
    (hK g).trans (Subgroup.mem_map_iff_mem (matHom_injective (AF F) σ Q))
  obtain rfl : i = ioH (AF F) σ hQ := MonoidHom.ext fun x => Subtype.ext (Units.ext (hi x.1 x.2))
  exact integrable_right hcm hJ hQ L ha hI.1 μ hμ
end GlobalTheory.DblHeightInt
