-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FSCrofton.measurePreserving_joinCol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T13:01:09.092289+00:00
-- url     : https://prove2.me/submissions/747bcefd-f3d3-4b8c-97ef-588294082082

import Mathlib
import Definitions.hex_34.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JoinCol
import Definitions.hex_2a.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAreaMultiplicityWeight
import Definitions.hex_3b.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralSplitColumn
import Theorems.hex_78.hex_34.Thm_GlobalTheory_CompanionTheory_FSCrofton_measurePreserving_joinEntry

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.L2DbarEstimates GlobalTheory.CompanionTheory.FSCrofton
open scoped ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FSCrofton
namespace GlobalTheory.CompanionTheory.FSCrofton
theorem _root_.solution (d : ℕ) {α : Type} [Fintype α] [DecidableEq α] (j₀ : α) :
    MeasurePreserving
      (fun p : (Fin d → ℂ) × (Fin d → {j : α // j ≠ j₀} → ℂ) => joinCol j₀ p.1 p.2)
      volume volume := by
  have h1 := (volume_measurePreserving_arrowProdEquivProdArrow ℂ ({j : α // j ≠ j₀} → ℂ) (Fin d)).symm
  have h2 := measurePreserving_pi (fun _ : Fin d => (volume : Measure (ℂ × ({j : α // j ≠ j₀} → ℂ))))
    (fun _ : Fin d => (volume : Measure (α → ℂ))) (fun _ => measurePreserving_joinEntry j₀)
  exact h2.comp h1
end GlobalTheory.CompanionTheory.FSCrofton
