-- Prove2me | solution 1 for GlobalTheory.T.potential_smooth_in_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:03:16.084952+00:00
-- url     : https://prove2.me/submissions/f433295e-cb17-473e-8e84-3b6e4395bb4c

import Mathlib
import Definitions.hex_e3.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialSmoothInChart
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_10.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialSmoothInChartStatement
import Theorems.hex_79.hex_c6.Thm_GlobalTheory_isPotential_contDiffAt_compatChart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) (P : LocPot X), IsPotential A P → ∀ ψ : OpenPartialHomeomorph X (Fin e → ℂ), IsCompatChart A ψ → ∀ z ∈ ψ.target, ContDiffAt ℝ ∞ (P.φ (ψ.symm z) ∘ ψ.symm) z := by
  first | exact @GlobalTheory.isPotential_contDiffAt_compatChart | exact GlobalTheory.isPotential_contDiffAt_compatChart | (intros; apply GlobalTheory.isPotential_contDiffAt_compatChart <;> assumption)
end _root_.GlobalTheory.T
