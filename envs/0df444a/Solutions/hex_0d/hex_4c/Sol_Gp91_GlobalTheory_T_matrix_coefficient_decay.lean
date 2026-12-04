-- Prove2me | solution 1 for Gp91.GlobalTheory.T.matrix_coefficient_decay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:07:54.726495+00:00
-- url     : https://prove2.me/submissions/4f06e34d-935b-4eaa-bb70-44d135847168

import Mathlib
import Definitions.hex_87.hex_e2.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_MatrixCoefficientDecay
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_a3.hex_45.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_MatrixCoefficientDecayStatement
import Theorems.hex_00.hex_ce.Thm_Gp91_GlobalTheory_BesselCoefBound_coef_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000
namespace Gp91
namespace _root_.Gp91.GlobalTheory.T
theorem _root_.solution : HypsG → ∀ (k r : ℕ) (ε : Fin (2 * r + k + 1) → Bool) (mu : Fin (2 * r + k + 1) → ℝ) (h : ℝ) (R : Rep k r), R.IsDG ε mu → Formalism.QuantumDeterminants.GapAtLeast ε mu h → GapOK k r h → ∀ x ∈ R.TK, ∀ y ∈ R.TK, ∀ m : ℕ, ∃ c : ℝ, ∀ a b : List (Mx k r), (∀ Y ∈ a, B.unitLie k r Y) → (∀ Y ∈ b, B.unitLie k r Y) → a.length + b.length ≤ m → ∀ g ∈ GG k r, B.gN g ^ (aOf r h - 1) * ‖⟪PI.UpqRep.dsigW (k := k) (r := r) R.σ a x, R.σ g (PI.UpqRep.dsigW (k := k) (r := r) R.σ b y)⟫_ℂ‖ ≤ c := by
  first | exact @GlobalTheory.BesselCoefBound.coef_bound | exact GlobalTheory.BesselCoefBound.coef_bound | (intros; apply GlobalTheory.BesselCoefBound.coef_bound <;> assumption)
end _root_.Gp91.GlobalTheory.T
end Gp91
