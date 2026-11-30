-- Prove2me | solution 1 for GlobalTheory.T.exists_finBasis_coeffs_embeddings_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:23:35.934238+00:00
-- url     : https://prove2.me/submissions/09968e2c-cc99-4e5f-a844-88012f5debfc

import Mathlib
import Definitions.hex_f1.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinBasisCoeffsEmbeddingsEval
import Definitions.hex_2b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinBasisCoeffsEmbeddingsEvalStatement
import Theorems.hex_18.hex_2c.Thm_GlobalTheory_embeddings_eval_onto


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : Type) [Field L] [NumberField L] (K : Type) [Field K] [CharZero K] (z : (L →+* K) → K), ∃ y : Fin (Module.finrank ℚ L) → K, ∀ σ : L →+* K, ∑ i, σ (Module.finBasis ℚ L i) * y i = z σ := by
  first | exact @GlobalTheory.embeddings_eval_onto | exact GlobalTheory.embeddings_eval_onto | (intros; apply GlobalTheory.embeddings_eval_onto <;> assumption)
end _root_.GlobalTheory.T
