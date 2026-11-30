-- Prove2me | solution 1 for GlobalTheory.ConjTwist.rev_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:45:24.681624+00:00
-- url     : https://prove2.me/submissions/3d00b094-1d10-4a45-9ab2-3dd545cae1b8

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d3.hex_1d.Def_ReciprocityTheory_DualLattices_FischerSelfNeZero
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_81.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetTwistedConjugateIsKTypeOfReversed
import Theorems.hex_9f.hex_df.Thm_GlobalTheory_ConjTwist_revMat_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S Matrix GlobalTheory.CompactHowe
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ConjTwist
variable {k : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin k) (Fin k) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.ConjTwist
theorem _root_.solution (hσ : IsURepOn (UJset (allPos k)) σ) {v : H} (hv : v ≠ 0) :
    σ (revMat k) v ≠ 0 := by
  rw [← norm_ne_zero_iff, hσ.2.1 _ revMat_mem, norm_ne_zero_iff]
  exact hv
end GlobalTheory.ConjTwist
