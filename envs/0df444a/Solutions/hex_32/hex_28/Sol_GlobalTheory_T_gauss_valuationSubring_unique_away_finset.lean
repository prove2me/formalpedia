-- Prove2me | solution 1 for GlobalTheory.T.gauss_valuationSubring_unique_away_finset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:20:42.574703+00:00
-- url     : https://prove2.me/submissions/fc5a37b5-3285-41c4-9a8c-a1c97f5f8af3

import Mathlib
import Definitions.hex_69.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaussExtensionUniqueOfGauss
import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_52.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaussExtensionUniqueOfGaussStatement
import Theorems.hex_87.hex_d2.Thm_GlobalTheory_BertiniNoether_gauss_extension_unique_of_gauss


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] [CharZero F] [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F] {L : Type} [Field L] [Algebra F L] (t : L), Transcendental F t → FiniteDimensional (IntermediateField.adjoin F {t}) L → ∃ S : Finset ℕ, ∀ q : ℕ, q.Prime → q ∉ S → ∀ V : ValuationSubring F, ((q : ℕ) : F) ∈ V.nonunits → ∀ W₁ W₂ : ValuationSubring L, Gauss t V W₁ → Gauss t V W₂ → W₁ = W₂ := by
  first | exact @GlobalTheory.BertiniNoether.gauss_extension_unique_of_gauss | exact GlobalTheory.BertiniNoether.gauss_extension_unique_of_gauss | (intros; apply GlobalTheory.BertiniNoether.gauss_extension_unique_of_gauss <;> assumption)
end _root_.GlobalTheory.T
