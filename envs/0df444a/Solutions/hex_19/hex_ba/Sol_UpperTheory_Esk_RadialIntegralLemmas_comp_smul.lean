-- Prove2me | solution 1 for UpperTheory.Esk.RadialIntegralLemmas.comp_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:49:19.879836+00:00
-- url     : https://prove2.me/submissions/ef1a044a-30fe-4478-9c3a-70897a054422

import Definitions.hex_88.hex_52.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ConjNeOne
import Definitions.hex_6f.hex_85.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_RadialIntegralUnitCircleEq
import Definitions.hex_da.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ExistsFix
import Definitions.hex_3f.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DualNumberUnitMulDecomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.RadialIntegralLemmas
open UpperTheory.Esk
namespace UpperTheory.Esk.RadialIntegralLemmas
theorem _root_.solution (h1 : B1a) (h : GL (Fin 2) ℝ) (f : P → ℂ) :
    (Integrable (fun z => f (h • z)) ↔ Integrable f) ∧ ∫ z, f (h • z) = ∫ z, f z := by
  unfold B1a at h1
  have hc : ∀ g : GL (Fin 2) ℝ, Continuous (fun z : P => g • z) := fun g => (h1.2.2 g).1
  have hm : MeasurePreserving (smulEquiv hc h) volume volume := (h1.2.2 h).2
  exact ⟨hm.integrable_comp_emb (smulEquiv hc h).measurableEmbedding, hm.integral_comp' f⟩
end UpperTheory.Esk.RadialIntegralLemmas
