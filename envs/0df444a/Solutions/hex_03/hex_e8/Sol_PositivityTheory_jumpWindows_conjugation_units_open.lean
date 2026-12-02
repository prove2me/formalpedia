-- Prove2me | solution 1 for PositivityTheory.jumpWindows.conjugation_units_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:19:25.285849+00:00
-- url     : https://prove2.me/submissions/5c98a706-7c0d-4522-987c-27f75964dced

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_11.hex_4a.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_ConjugationOnUnits
import Theorems.hex_70.hex_65.Thm_PositivityTheory_jumpWindows_ConjugationOnUnits_rapidFam_span
import Theorems.hex_bf.hex_5a.Thm_PositivityTheory_jumpWindows_ConjugationOnUnits_good_gen
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
open PositivityTheory.jumpWindows
open ConjugationOnUnits
namespace PositivityTheory.jumpWindows
theorem _root_.solution : S2 → S4 → S6 := by
  intro hS2 hS4 ι _ a X _ _ _ ρ hρ V _ _ _ _ _ μ _ β hβ O σ τ hO hσ hτ hστ
  obtain ⟨-, -, -, -, -, hD⟩ := hS2 ι a X ρ hρ
  let gen : Set (V → X) := {G | ∃ (η : V → ℂ) (w : X), ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
    tsupport η ⊆ O ∧ SmV ρ w ∧ G = FT μ β (fun x => η x • orb ρ w (σ x))}
  have hmem : ∀ (η : V → ℂ) (w : X), ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ O →
      SmV ρ w → FT μ β (fun x => η x • orb ρ w (σ x)) ∈ Submodule.span ℂ gen :=
    fun η w h1 h2 h3 h4 => Submodule.subset_span ⟨η, w, h1, h2, h3, h4, rfl⟩
  refine ⟨Submodule.span ℂ gen, rapidFam_span fun G hG => ?_, hmem⟩
  obtain ⟨η, w, h1, h2, h3, h4, rfl⟩ := hG
  exact good_gen ρ μ β hS4 hβ hD hO hσ hτ hστ hmem h1 h2 h3 h4
end PositivityTheory.jumpWindows
