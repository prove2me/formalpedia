-- Prove2me | solution 1 for P2M_PositivityTheory_Sph_locDataV__eeffec5a5ea0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:41:18.559345+00:00
-- url     : https://prove2.me/submissions/da0be230-e706-40d9-a6c3-12e3396d0299

import Definitions.hex_df.hex_44.Def_Development_WeilBound_ThetaLifts_SphericalLattices_HoweDefs
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_e8.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInertLocalUniformizerImports
import Definitions.hex_ea.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalChartInertPlaceUnitaryPairStatement
import Definitions.hex_c8.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInertPlaceLocalHeisenbergEndomorphismStatement
import Definitions.hex_77.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceLocalHeisenbergOperatorsLawStatement
import Definitions.hex_a9.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceVacuumIsLocalVacuumChartStatement
import Definitions.hex_af.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearModelOppositeLagrangianUnitaryOpStatement
import Definitions.hex_fa.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanHeisenbergTranslatesVacuumInertPlaceStatement
import Definitions.hex_9d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalWeilHomFinitePlaceStatement
import Definitions.hex_7d.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceWeilNormalisesHeisenbergStatement
import Definitions.hex_51.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceIntegralUnitaryPointsFixVacuumStatement
import Definitions.hex_a1.hex_7c.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LocDataVAlt
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_f2.hex_2d.Thm_GlobalTheory_DominatesStalk_eq_top_iff
import Theorems.hex_21.hex_45.Thm_GlobalTheory_T_exists_inertPlace_local_heisenbergEndomorphism
import Theorems.hex_c1.hex_99.Thm_GlobalTheory_T_exists_localChart_inertPlace_unitaryPair
import Theorems.hex_a7.hex_20.Thm_GlobalTheory_T_exists_localWeilHom_finitePlace
import Theorems.hex_a3.hex_23.Thm_GlobalTheory_T_exists_smul_vac_eq_of_localVacuum_linearModel
import Theorems.hex_da.hex_19.Thm_GlobalTheory_T_inertPlace_integralUnitaryPoints_fix_vacuum
import Theorems.hex_92.hex_7b.Thm_GlobalTheory_T_inertPlace_localHeisenbergOperators_law
import Theorems.hex_c8.hex_4d.Thm_GlobalTheory_T_inertPlace_vacuum_isLocalVacuum_chart
import Theorems.hex_76.hex_0b.Thm_GlobalTheory_T_inertPlace_weil_normalises_heisenberg
import Theorems.hex_90.hex_01.Thm_GlobalTheory_T_span_heisenbergTranslates_vacuum_inertPlace
import Theorems.hex_e7.hex_47.Thm_GlobalTheory_ToricDistribution_Corr_unr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.KFinLoc
namespace PositivityTheory.Sph
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    {B : Base F E} {a a' : ℕ} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
    (hTr : IsTriple B G X om om') {v : Pl F} {w : HeightOneSpectrum (𝓞 E)} (hw : Formalism.UG.IsInertAt F E v w)
    (hv : v ∉ X.T) : LocData G.M' om' v := by
  obtain ⟨ϖ, σL, q, δ, JS, JT, ψL, κ, ιS, ιT, hC⟩ := GlobalTheory.T.exists_localChart_inertPlace_unitaryPair F E σ B a a' G X om om' hTr v w hw hv
  have hC' := hC
  obtain ⟨unr, hodd, intS, intT, hS, hT, hδ, p1, p2, -, -, -, -, -, hιS, hιT, hKS, hKT⟩ := hC'
  obtain ⟨ρ, hρ⟩ := GlobalTheory.T.exists_inertPlace_local_heisenbergEndomorphism F E σ B a a' G X om om' hTr v w hw hv ϖ σL q δ JS JT ψL κ ιS ιT hC
  obtain ⟨ω, hω⟩ := GlobalTheory.T.exists_localWeilHom_finitePlace F E σ B a a' G X om om' hTr v w hw hv σL JS JT ιS ιT hιS hιT
  obtain ⟨r0, rmul⟩ := GlobalTheory.T.inertPlace_localHeisenbergOperators_law F E σ B a a' G X om om' hTr v w hw hv ϖ σL q δ JS JT ψL κ ιS ιT hC ρ hρ
  obtain ⟨s, hs, hs0, hsv⟩ := GlobalTheory.T.inertPlace_vacuum_isLocalVacuum_chart F E σ B a a' G X om om' hTr v w hw hv ϖ σL q δ JS JT ψL κ ιS ιT hC ρ hρ
  have hline := GlobalTheory.T.exists_smul_vac_eq_of_localVacuum_linearModel F E σ B a a' G X om om' hTr v w hw hv ϖ σL q δ JS JT ψL κ ιS ιT hC ρ hρ s
  have hspan := GlobalTheory.T.span_heisenbergTranslates_vacuum_inertPlace F E σ B a a' G X om om' hTr v w hw hv ϖ σL q δ JS JT ψL κ ιS ιT hC ρ hρ s hs
  have hnorm := GlobalTheory.T.inertPlace_weil_normalises_heisenberg F E σ B a a' G X om om' hTr v w hw hv ϖ σL q δ JS JT ψL κ ιS ιT hC ρ hρ ω hω
  have hfix := GlobalTheory.T.inertPlace_integralUnitaryPoints_fix_vacuum F E σ B a a' G X om om' hTr v w hw hv ϖ σL q δ JS JT ψL κ ιS ιT hC ω hω s hs
  refine ⟨w.adicCompletion E, inferInstance, inferInstance, inferInstance, inferInstance, ϖ, σL, q, δ, JS, JT, ψL, ρ, ω,
    ιS, ιT, s, ⟨unr, hodd, intS, intT, hS, hT, hδ, p1, p2, r0, rmul, ?_, hnorm, ?_⟩, hs0, hsv, hspan, hs,
    hιS, hιT, hKS, hKT, fun g h m φ₁ hφ₁ => hω g h m φ₁ hφ₁⟩
  · rw [eq_top_iff, ← hspan]
    exact Submodule.span_mono (by rintro _ ⟨x, rfl⟩; exact ⟨x, s, hsv, rfl⟩)
  · intro g h hg hh t ht
    obtain ⟨c, rfl⟩ := hline t hs ht
    rw [map_smul, hfix g h hg hh]
end PositivityTheory.Sph
