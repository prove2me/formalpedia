-- Prove2me | solution 1 for GlobalTheory.T.theta_zero_one_skew_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:31:00.553357+00:00
-- url     : https://prove2.me/submissions/6afd1040-a433-4a17-9d81-e6747b7a0d3c

import Mathlib
import Definitions.hex_1d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaZeroOneSkewConj
import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_cd.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaZeroOneSkewConjStatement
import Theorems.hex_68.hex_f4.Thm_GlobalTheory_HermFrame_thetaZeroOne_eq_neg_conj_thetaOneZero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℂ E] (ι : Type) [Fintype ι] (n : ℕ) (U : Set (ι → ℂ))
    (H : (ι → ℂ) → Matrix (Fin n) (Fin n) ℂ) (Y : Set E) (π : E → ι → ℂ)
    (A e : E → Matrix (Fin n) (Fin n) ℂ),
    IsPosFrame U H → IsFlagFamily Y U π A → IsUnitaryFlagFrame Y H π A e → ∀ y ∈ Y, ∀ k l η, thetaZeroOne e y η k l = -conj (thetaOneZero H π e y η l k) := by
  first | exact @GlobalTheory.HermFrame.thetaZeroOne_eq_neg_conj_thetaOneZero | exact GlobalTheory.HermFrame.thetaZeroOne_eq_neg_conj_thetaOneZero | (intros; apply GlobalTheory.HermFrame.thetaZeroOne_eq_neg_conj_thetaOneZero <;> assumption)
end _root_.GlobalTheory.T
