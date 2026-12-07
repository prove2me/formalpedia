-- Prove2me | solution 1 for GlobalTheory.T.deltaRingStructure_delta_frobenius_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:48:11.028714+00:00
-- url     : https://prove2.me/submissions/82037f17-f183-4b63-8f9a-41c55caf51e4

import Mathlib
import Definitions.hex_cc.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeltaRingStructureDeltaFrobeniusComm
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_cc.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeltaRingStructureDeltaFrobeniusCommStatement
import Theorems.hex_93.hex_8d.Thm_P2M_GlobalTheory_BSP_Delta_____comm_235efbdc77d6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] (D : Delta l A) (a : A), D.δ (D.φ a) = D.φ (D.δ a) := by
  first | exact @GlobalTheory.BSP.Delta.δ_φ_comm | exact GlobalTheory.BSP.Delta.δ_φ_comm | (intros; apply GlobalTheory.BSP.Delta.δ_φ_comm <;> assumption)
end _root_.GlobalTheory.T
