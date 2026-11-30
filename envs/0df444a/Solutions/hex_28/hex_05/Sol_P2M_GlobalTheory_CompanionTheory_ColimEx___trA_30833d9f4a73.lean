-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_ColimEx___trA_30833d9f4a73
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:30:07.890435+00:00
-- url     : https://prove2.me/submissions/905d2605-9f82-47ae-bc01-6ca398b339d8

import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_dc.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DirectedSystemTrR
import Theorems.hex_02.hex_7c.Thm_P2M_GlobalTheory_CompanionTheory_ColimEx___apply_de32bcaff0c4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ColimEx
variable {A : Type} [CommRing A] {G : ℕ → Type} [∀ n, CommRing (G n)] [∀ n, Algebra A (G n)]
  (f : ∀ n, G n →ₐ[A] G (n + 1))
namespace GlobalTheory.CompanionTheory.ColimEx
theorem _root_.solution (i j : ℕ) (h : i ≤ j) (x : G i) : ι f j (trA f i j h x) = ι f i x := by
  rw [ι_apply, ι_apply]
  exact Ring.DirectLimit.of_f (G := G) (f := fun i j h => trR f i j h) h x
end GlobalTheory.CompanionTheory.ColimEx
