-- Prove2me | solution 1 for GlobalTheory.T.square_integrable_iff_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:00:43.606129+00:00
-- url     : https://prove2.me/submissions/bd0a9ccb-e1d2-4264-a55d-9fd9b42531fa

import Mathlib
import Definitions.hex_77.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SquareIntegrableIffExtension
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_1a.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SquareIntegrableIffExtensionStatement
import Theorems.hex_77.hex_77.Thm_GlobalTheory_SqIntSU_sqInt_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ), 1 ≤ n → ∀ (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (m : ℤ) (π' π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), Ext ε m π' π → IsURepOn (UJset ε) π → (IsSqIntOn ε π ↔ IsSqIntS ε π') := by
  first | exact @GlobalTheory.SqIntSU.sqInt_iff | exact GlobalTheory.SqIntSU.sqInt_iff | (intros; apply GlobalTheory.SqIntSU.sqInt_iff <;> assumption)
end _root_.GlobalTheory.T
