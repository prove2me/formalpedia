-- Prove2me | solution 1 for GlobalTheory.T.frame_block_zero_stabilizes_flag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:37:42.289019+00:00
-- url     : https://prove2.me/submissions/34cb7c44-39f0-4346-8c9f-192a42994a25

import Mathlib
import Definitions.hex_e4.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameBlockZeroStabilizesFlag
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_f8.hex_9b.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelPar
import Definitions.hex_72.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodConstOfAniso
import Definitions.hex_e9.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumFrameIdem
import Definitions.hex_a2.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameBlockZeroStabilizesFlagStatement
import Theorems.hex_93.hex_46.Thm_GlobalTheory_CompanionTheory_RapidDecay_stabilises_flag_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RapidDecay
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] (S : E →+* E) (n r : ℕ) (J : Matrix (Fin n) (Fin n) E) (X Y : Matrix (Fin n) (Fin r) E), cT S Y * J * X = 1 → ∀ (g : Matrix (Fin n) (Fin n) E) (j : Fin r), (∀ α β : FrameIx r, frameLev j α < 2 → frameLev j β = 2 → frameIdem S J X Y α * g * frameIdem S J X Y β = 0) → ∀ l : Fin r, l ≤ j → ∃ b : Fin r → E, g *ᵥ (fun a => X a l) = X *ᵥ b ∧ ∀ m : Fin r, j < m → b m = 0 := by
  first | exact @GlobalTheory.CompanionTheory.RapidDecay.stabilises_flag_span | exact GlobalTheory.CompanionTheory.RapidDecay.stabilises_flag_span | (intros; apply GlobalTheory.CompanionTheory.RapidDecay.stabilises_flag_span <;> assumption)
end _root_.GlobalTheory.T
