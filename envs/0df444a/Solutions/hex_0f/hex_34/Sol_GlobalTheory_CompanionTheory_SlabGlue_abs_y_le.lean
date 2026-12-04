-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SlabGlue.abs_y_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:16:57.608854+00:00
-- url     : https://prove2.me/submissions/e81142ae-8969-49d4-9884-41199801f985

import Mathlib
import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
import Definitions.hex_56.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SetLIntegralLeOfBound
import Theorems.hex_5e.hex_6e.Thm_GlobalTheory_CompanionTheory_SlabGlue_y_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SlabGlue
open PositivityTheory.Rg.Rs.An
namespace GlobalTheory.CompanionTheory.SlabGlue
theorem _root_.solution {n : ℕ} (y : Fin n → ℝ) (hl : ∀ i : Fin n, (i : ℕ) + 1 = n → 0 ≤ y i ∧ y i ≤ 1)
    (hd : ∀ j : Fin (n - 1), 0 ≤ sr y ((j : ℕ) + 1) ∧ sr y ((j : ℕ) + 1) ≤ 1) (i : Fin n) :
    |y i| ≤ n := by
  have hi := i.2
  obtain ⟨h1, h2⟩ := y_bound y hl hd (n - 1 - i) i (by omega)
  rw [abs_of_nonneg h1]
  have : ((n - 1 - (i : ℕ) : ℕ) : ℝ) + 1 ≤ n := by
    have : n - 1 - (i : ℕ) + 1 ≤ n := by omega
    exact_mod_cast this
  linarith
end GlobalTheory.CompanionTheory.SlabGlue
