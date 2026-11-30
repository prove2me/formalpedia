-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnitaryLog.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:58:36.972749+00:00
-- url     : https://prove2.me/submissions/104d8d03-d5b4-4166-9b39-b8b85e138101

import Mathlib
import Definitions.hex_6e.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormRankFour
import Definitions.hex_30.hex_49.Def_Development_AutomorphicSpectrum_Proofs_HermitianForms_Imports
import Theorems.hex_a5.hex_ea.Thm_Formalism_FourierDecayAlt_P_HermitianFormRankFour_unitary_log


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitaryLog
namespace GlobalTheory.CompanionTheory.UnitaryLog
theorem _root_.solution : ∀ (n : ℕ) (g : Matrix.unitaryGroup (Fin n) ℂ),
    ∃ X : Matrix (Fin n) (Fin n) ℂ, Xᴴ = -X ∧
      (g : Matrix (Fin n) (Fin n) ℂ) = NormedSpace.exp X := by
  intro n g
  have hA : (g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.1 g.2
  obtain ⟨B, h1, h2⟩ := Formalism.FourierDecayAlt.P.HermitianFormRankFour.unitary_log _ hA
  exact ⟨B, h1, h2.symm⟩
end GlobalTheory.CompanionTheory.UnitaryLog
