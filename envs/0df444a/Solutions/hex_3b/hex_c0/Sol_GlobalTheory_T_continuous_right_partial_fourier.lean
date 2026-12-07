-- Prove2me | solution 1 for GlobalTheory.T.continuous_right_partial_fourier
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:34:45.022864+00:00
-- url     : https://prove2.me/submissions/2012954a-352a-48ca-8c96-95cd205ae038

import Mathlib
import Definitions.hex_ea.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRightPartialFourier
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_09.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRightPartialFourierStatement
import Theorems.hex_ed.hex_1d.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_PfCont_continuous_Rpart_Pf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F Circle), IsStd ψ → ∀ Φ ∈ LFS.SB F, ∀ h : GL (Fin 2) F, Continuous fun z : GL (Fin 2) F => Rpart ψ (Pf Φ h z) := by
  first | exact @GlobalTheory.CompanionTheory.GL2DualWhittakerPair.PfCont.continuous_Rpart_Pf | exact GlobalTheory.CompanionTheory.GL2DualWhittakerPair.PfCont.continuous_Rpart_Pf | (intros; apply GlobalTheory.CompanionTheory.GL2DualWhittakerPair.PfCont.continuous_Rpart_Pf <;> assumption)
end _root_.GlobalTheory.T
