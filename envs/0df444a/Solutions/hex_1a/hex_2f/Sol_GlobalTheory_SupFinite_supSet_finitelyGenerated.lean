-- Prove2me | solution 1 for GlobalTheory.SupFinite.supSet_finitelyGenerated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:29:02.067093+00:00
-- url     : https://prove2.me/submissions/2847b1f6-ec80-406d-b647-9f54bc2ca12b

import Mathlib
import Definitions.hex_37.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGood
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_ProjectiveLattices_MulCMemSec
import Definitions.hex_0c.hex_6d.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtGeo
import Definitions.hex_8e.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsModelPushInvertibleOverCompleteDVR
import Definitions.hex_81.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIntegralFramesModelInvertiblePushforward
import Definitions.hex_86.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NumberFieldFinitePlaceCompletionEmbedding
import Definitions.hex_01.hex_96.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NaturalRuleValueBaseChangeOfIsReduced
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAlgebraMapEqOfValVLeOne
import Definitions.hex_c9.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NoCommonZeroOfFiniteValues
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_9b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompactifiedModuliPartOne
import Definitions.hex_f5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModuliSchemePolarizedAbelianLevel
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_c8.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FullObjOfSecondTyping
import Definitions.hex_62.hex_3f.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_CubeMapTripleProductUnique
import Definitions.hex_62.hex_13.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTopBaseModel
import Definitions.hex_88.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoOfNoTwoTorsion
import Definitions.hex_e5.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupSetFinitelyGenerated
import Theorems.hex_5e.hex_ce.Thm_GlobalTheory_SupFinite_supModule_fg
import Theorems.hex_b1.hex_ef.Thm_Formalism_L2_PjFree_cusp_le_sec
import Theorems.hex_35.hex_92.Thm_Formalism_L2_Pj_cusp_le_sec
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.GoodPts
open GlobalTheory GlobalTheory.SupFinite
namespace GlobalTheory.SupFinite
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (r : ℕ) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r), (∀ σ, GoodEmb c σ → IsUnf (U σ)) → ∀ (la : HeightOneSpectrum (𝓞 c.F)) (p : ℕ), p.Prime → (p : 𝓞 c.F) ∈ la.asIdeal → l.GoodAt p → ∀ (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ), Dom a n → FiniteDimensional c.F (cusp Xo c U a n) → ∃ (m : ℕ) (g : Fin m → Rul Xo c), (∀ i, g i ∈ supSet Xo c la (cusp Xo c U a n)) ∧ ∀ f ∈ supSet Xo c la (cusp Xo c U a n), ∃ o : Fin m → c.F, (∀ i, la.valuation c.F (o i) ≤ 1) ∧ f = ∑ i, o i • g i := by
  intro E _ _ _ H Dw l Xo c r U _ la p hp hpl hg a n _ hfd
  obtain ⟨m, g, hspan⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (supModule_fg Xo c hp hpl hg (cusp Xo c U a n) (cusp_le_sec Xo c U a n))
  refine ⟨m, g, fun i => ?_, fun f hf => ?_⟩
  · have : g i ∈ supModule Xo c la (cusp Xo c U a n) := hspan ▸ Submodule.subset_span ⟨i, rfl⟩
    exact this
  · have hf' : f ∈ supModule Xo c la (cusp Xo c U a n) := hf
    rw [← hspan, Submodule.mem_span_range_iff_exists_fun] at hf'
    obtain ⟨o, ho⟩ := hf'
    exact ⟨fun i => o i, fun i => (o i).2, ho.symm⟩
end GlobalTheory.SupFinite
