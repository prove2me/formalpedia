-- Prove2me | solution 1 for GlobalTheory.T.adele_archimedean_inclusion_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:35:50.607111+00:00
-- url     : https://prove2.me/submissions/229dfd2f-0a9a-4049-9d5d-9af50bb36d07

import Mathlib
import Definitions.hex_a6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleArchimedeanInclusionContinuous
import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombineApply
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_fe.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleArchimedeanInclusionContinuousStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_f9.hex_a8.Thm_GlobalTheory_DecCont_continuous_symm_inf
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Matrix TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E], NumberField.IsTotallyReal F → ∀ Φ : AE F E ≃+* (InfinitePlace F → ℂ) × (E ⊗[F] FiniteAdeleRing (𝓞 F) F), (∀ u : AdeleRing (𝓞 F) F, u.2 = 0 → Φ (algebraMap (AdeleRing (𝓞 F) F) (AE F E) u) = (fun w => InfinitePlace.Completion.extensionEmbedding w (u.1 w), 0)) → Continuous (fun c : InfinitePlace F → ℂ => Φ.symm (c, 0)) := by
  first | exact @GlobalTheory.DecCont.continuous_symm_inf | exact GlobalTheory.DecCont.continuous_symm_inf | (intros; apply GlobalTheory.DecCont.continuous_symm_inf <;> assumption)
end _root_.GlobalTheory.T
