-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.CornerEmbeddingGL.continuous_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:02:59.388607+00:00
-- url     : https://prove2.me/submissions/d8abe7b7-74e6-407f-adec-99f35d843555

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_8a.hex_e5.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_CornerEmbeddingGL
import Theorems.hex_5f.hex_14.Thm_PositivityTheory_AdelicQuotientData_CornerEmbeddingGL_emb_inv
import Theorems.hex_1a.hex_36.Thm_PositivityTheory_AdelicQuotientData_CornerEmbeddingGL_continuous_embM
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.CornerEmbeddingGL
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] {k m : ℕ}
variable {ι : GL (Fin k) R →* GL (Fin m) R}
namespace PositivityTheory.AdelicQuotientData.CornerEmbeddingGL
theorem _root_.solution (hι : IsEmb ι) : Continuous ι := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · have e : (Units.val ∘ ι) = embM m ∘ (fun g : GL (Fin k) R => g.val) := funext hι
    rw [e]
    exact continuous_embM.comp Units.continuous_val
  · have e : (fun g => ((ι g)⁻¹ : GL (Fin m) R).val) = embM m ∘ (fun g : GL (Fin k) R => (g⁻¹).val) :=
      funext (emb_inv hι)
    rw [e]
    exact continuous_embM.comp Units.continuous_coe_inv
end PositivityTheory.AdelicQuotientData.CornerEmbeddingGL
