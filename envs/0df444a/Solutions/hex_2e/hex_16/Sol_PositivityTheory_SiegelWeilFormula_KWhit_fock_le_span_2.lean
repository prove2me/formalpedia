-- Prove2me | solution 2 for PositivityTheory.SiegelWeilFormula.KWhit.fock_le_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:40:50.896162+00:00
-- url     : https://prove2.me/submissions/65fdfa1c-954c-4a95-97bd-071b484ecf2d

import Definitions.hex_79.hex_7d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_WhitKOfSteps
import Definitions.hex_bc.hex_ad.Def_Development_WeilBound_ThetaLifts_LatticeBasics_IsCompactIntV
import Definitions.hex_1d.hex_d7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_PureGenSubFock
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_4c.hex_9d.Thm_GlobalTheory_ThK_Dbl_Dense_mem_span_pf
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KWhit
open PositivityTheory.SiegelWeilFormula
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.SiegelWeilFormula.KWhit
theorem _root_.solution {d : SD σ} (R : RD d) : R.fock ≤ Submodule.span ℂ (pureGen R) := by
  show Submodule.span ℂ _ ≤ _
  refine Submodule.span_le.2 ?_
  rintro f ⟨P, g, hg, rfl⟩
  have hg' := Dense.mem_span_pf hg
  have hmap : genL R P g ∈ Submodule.span ℂ (genL R P '' {h | ∃ φ, Dense.Good φ ∧ h = Dense.pf φ}) := by
    rw [Submodule.span_image]
    exact Submodule.mem_map_of_mem hg'
  refine Submodule.span_mono ?_ hmap
  rintro _ ⟨h, ⟨φ, hφ, rfl⟩, rfl⟩
  exact ⟨P, φ, hφ, rfl⟩
end PositivityTheory.SiegelWeilFormula.KWhit
