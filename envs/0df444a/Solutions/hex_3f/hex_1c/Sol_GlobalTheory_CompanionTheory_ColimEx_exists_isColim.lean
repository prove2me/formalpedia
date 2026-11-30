-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ColimEx.exists_isColim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:49:44.957245+00:00
-- url     : https://prove2.me/submissions/dd6390dc-78d6-4f3c-afcc-3593f61ff6cb

import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_dc.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DirectedSystemTrR
import Theorems.hex_ac.hex_c6.Thm_GlobalTheory_CompanionTheory_ColimEx_isColim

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
namespace GlobalTheory.CompanionTheory.ColimEx
theorem _root_.solution : ∀ (A : Type) [CommRing A](G : ℕ → Type) [∀ n, CommRing (G n)] [∀ n, Algebra A (G n)] (f : ∀ n, G n →ₐ[A] G (n + 1)), ∃ (L : Type) (_ : CommRing L) (_ : Algebra A L), ∃ ι : ∀ n, G n →ₐ[A] L, IsColim f ι :=
  fun A _ G _ _ f => ⟨GlobalTheory.CompanionTheory.ColimEx.Lim f, inferInstance, inferInstance, GlobalTheory.CompanionTheory.ColimEx.ι f,
    GlobalTheory.CompanionTheory.ColimEx.isColim f⟩
end GlobalTheory.CompanionTheory.ColimEx
