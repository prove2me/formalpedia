-- Prove2me | solution 1 for GlobalTheory.T.dominanceOrderLE_of_mem_spanWeightVectorsDominatedBy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:53:28.676693+00:00
-- url     : https://prove2.me/submissions/d2d84e59-fad8-4ff4-8e31-8ee1ce689b26

import Mathlib
import Definitions.hex_ad.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominanceOrderLEOfMemSpanWeightVectorsDominatedB
import Mathlib
import Definitions.hex_e1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyRep
import Definitions.hex_0b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominanceOrderLEOfMemSpanWeightVectorsDominatedBStatement
import Theorems.hex_3d.hex_55.Thm_GlobalTheory_AlgWtHW_DomLEOfSle_domLE_of_mem_Sle


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP NumberField GlobalTheory.AlgWtHW
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (Φ : GL (Fin n) ℂ → Matrix ι ι ℂ), IsPolyRep Φ → ∀ (μ lam : Fin n → ℤ) (w : ι → ℂ), IsWtVec Φ μ w → w ≠ 0 → w ∈ Sle Φ lam → DomLE μ lam := by
  first | exact @GlobalTheory.AlgWtHW.DomLEOfSle.domLE_of_mem_Sle | exact GlobalTheory.AlgWtHW.DomLEOfSle.domLE_of_mem_Sle | (intros; apply GlobalTheory.AlgWtHW.DomLEOfSle.domLE_of_mem_Sle <;> assumption)
end _root_.GlobalTheory.T
