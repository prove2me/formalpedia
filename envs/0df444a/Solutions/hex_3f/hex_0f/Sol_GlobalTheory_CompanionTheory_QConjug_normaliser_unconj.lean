-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QConjug.normaliser_unconj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:19:24.80893+00:00
-- url     : https://prove2.me/submissions/d07a63ed-a9ca-44ab-a495-2a2825253427

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_6f.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormaliserUnconj
import Theorems.hex_43.hex_3a.Thm_GlobalTheory_CompanionTheory_QConjug_normaliser_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QConjug
variable {G : Type} [Group G]
variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableSingletonClass G]
namespace GlobalTheory.CompanionTheory.QConjug
theorem _root_.solution {H H' : Subgroup G} {g : G} (hH' : ∀ x, x ∈ H' ↔ g * x * g⁻¹ ∈ H)
    {ρ : G → ℝ≥0∞} (hρ : IsQuotNormaliser H' Measure.count ρ) :
    IsQuotNormaliser H Measure.count (fun x => ρ (g⁻¹ * x)) := by
  have h2 : ∀ x, x ∈ H ↔ g⁻¹ * x * g⁻¹⁻¹ ∈ H' := by
    intro x
    rw [hH', show g * (g⁻¹ * x * g⁻¹⁻¹) * g⁻¹ = x by group]
  exact normaliser_conj h2 hρ
end GlobalTheory.CompanionTheory.QConjug
