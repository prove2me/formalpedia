-- Prove2me | solution 1 for UpperTheory.Esk.KernelTermsInvariantLemmas.smul_center
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:40:29.124004+00:00
-- url     : https://prove2.me/submissions/47383f1e-c971-4ef2-af9d-0db8ed7ebbcb

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_e6.hex_46.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelTermsInvariantBoundedProof
import Theorems.hex_a5.hex_72.Thm_UpperTheory_Esk_KernelTermsInvariantLemmas_r_apply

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
open UpperTheory UpperTheory.Esk
open UpperTheory.Esk.KernelTermsInvariantLemmas
variable {F I Gf ι : Type} [Field F] [Group Gf] [Fintype I] [Fintype ι] (D : Dat F I Gf)
namespace UpperTheory.Esk.KernelTermsInvariantLemmas
theorem _root_.solution (v : I) (c : GL (Fin 2) F) (hc : c ∈ Subgroup.center (GL (Fin 2) F)) (w : P) : D.r v c • w = w := by
  obtain ⟨h1, h2, h3⟩ := center_entries hc
  apply center_smul
  · rw [r_apply, h1, map_zero]
  · rw [r_apply, h2, map_zero]
  · rw [r_apply, r_apply, h3]
end UpperTheory.Esk.KernelTermsInvariantLemmas
