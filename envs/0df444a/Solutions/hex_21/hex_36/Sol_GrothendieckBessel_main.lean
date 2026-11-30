-- Prove2me | solution 1 for GrothendieckBessel.main
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:11:58.200664+00:00
-- url     : https://prove2.me/submissions/5204bd22-02db-48bb-8dcd-10bcc1d6e8cf

import Definitions.hex_69.hex_bc.Def_Lean_Code_Main
import Definitions.hex_fa.hex_7e.Def_Showcase_WithProofs
import Theorems.hex_68.hex_c7.Thm_GrothendieckBessel_main_withProof

set_option autoImplicit true
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace
open GrothendieckBessel
namespace GrothendieckBessel
theorem _root_.solution
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (x : ℕ → H) (hx : BesselSequenceBoundOne x) :
    ∃ f : ℕ → ℝ → ℂ,
      (∀ j, AEStronglyMeasurable (f j) μ) ∧
      (∀ j t, t ∈ unitInterval → ‖f j t‖ ≤ 1) ∧
      ∀ j k,
        ⟪x k, x j⟫_ℂ =
          ∫ t in unitInterval, f j t * star (f k t) := by
  exact main_withProof H x hx
end GrothendieckBessel
