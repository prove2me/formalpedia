-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LR.top_of_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:52:25.190963+00:00
-- url     : https://prove2.me/submissions/ae41e500-42b0-4b95-8188-9ea33f51d734

import Definitions.hex_d1.hex_83.Def_Formalism_PieriBlockIdeals_StatementLR
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f1.hex_ff.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightMemWZero
import Theorems.hex_1f.hex_09.Thm_Formalism_CohomologicalDescent_LR_closed_of_stable
import Theorems.hex_0b.hex_6a.Thm_Formalism_CohomologicalDescent_LD_ld_blockWt_anti
import Theorems.hex_81.hex_20.Thm_Formalism_GradedWeylDivisibility_closedEqNabla
import Theorems.hex_1b.hex_b1.Thm_Formalism_GradedWeylDivisibility_hwInClosed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
namespace Formalism.CohomologicalDescent.LR
theorem _root_.solution (p q w : ℕ) (lam2 : Fin q → ℕ) (ha : Antitone lam2) (hb : ∀ b, lam2 b ≤ w)
    (U : Submodule ℚ (VQ p q w lam2)) (hU : ∀ a b, ∀ x ∈ U, EV p q w lam2 a b x ∈ U) (hne : U ≠ ⊥) : U = ⊤ := by
  have hanti := LD.ld_blockWt_anti p q w lam2 ha hb
  have hcl := closed_of_stable p q w lam2 U hU
  have hle : U.map (dualWeyl ℚ (p + q) (p + q) (LD.blockWt p q w lam2)).subtype ≤
      dualWeyl ℚ (p + q) (p + q) (LD.blockWt p q w lam2) := by
    rintro f ⟨x, _, rfl⟩
    exact x.2
  have hne' : U.map (dualWeyl ℚ (p + q) (p + q) (LD.blockWt p q w lam2)).subtype ≠ ⊥ := by
    intro h0
    apply hne
    rw [eq_bot_iff]
    intro x hx
    have hx' : (x : MvPolynomial (Fin (p + q) × Fin (p + q)) ℚ) ∈
        U.map (dualWeyl ℚ (p + q) (p + q) (LD.blockWt p q w lam2)).subtype := ⟨x, hx, rfl⟩
    rw [h0, Submodule.mem_bot] at hx'
    rw [Submodule.mem_bot]
    exact Subtype.ext hx'
  have hhw := hwInClosed _ _ le_rfl _ hanti _ hle hcl hne'
  have heq := closedEqNabla _ _ le_rfl _ hanti _ hle hcl hhw
  rw [eq_top_iff]
  intro x _
  have hx : (x : MvPolynomial (Fin (p + q) × Fin (p + q)) ℚ) ∈
      U.map (dualWeyl ℚ (p + q) (p + q) (LD.blockWt p q w lam2)).subtype := by
    rw [heq]; exact x.2
  obtain ⟨y, hy, hyx⟩ := hx
  have : y = x := Subtype.ext hyx
  rwa [← this]
end Formalism.CohomologicalDescent.LR
