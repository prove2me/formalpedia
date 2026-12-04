-- Prove2me | solution 1 for GlobalTheory.T.hInv_quot_iInf_ker_retractions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:21:22.554666+00:00
-- url     : https://prove2.me/submissions/91ea7840-0346-4d9b-b7db-4b2fe0a43b92

import Mathlib
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomotopyInvQuotIInfKerRetractions
import Mathlib
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HInv
import Definitions.hex_95.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimLtTopOfEssFiniteType
import Definitions.hex_3a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleHomotopyInvariantTwistsOfRingEquivStatement
import Definitions.hex_38.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleHomotopyInvariantTwistsOfSubsingletonStatement
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleHomotopyInvariantTwistsOfClosedCoverStatement
import Definitions.hex_62.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomotopyInvQuotIInfKerRetractionsStatement
import Theorems.hex_14.hex_93.Thm_GlobalTheory_homotopyInv_quot_iInf_ker_retractions


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (q : ℕ) [NeZero q] (D T E : Type) [CommRing D] [IsDomain D] [CommRing T] [IsDomain T] [Algebra D T] [Algebra.IsIntegral D T] [CommRing E] [Algebra D E] [Algebra.IsIntegral D E], IsUnit (q : D) → HInv q T → (∀ (E' : Type) [CommRing E'] [Algebra D E'] [Algebra.IsIntegral D E'] (s : D), s ≠ 0 → algebraMap D E' s = 0 → HInv q E') → ∀ (ι : T →ₐ[D] E) (X : Finset (E →ₐ[D] T)), (∀ χ ∈ X, χ.comp ι = AlgHom.id D T) → HInv q (E ⧸ ⨅ χ ∈ X, RingHom.ker χ) := by
  first | (exact @GlobalTheory.homotopyInv_quot_iInf_ker_retractions) | (exact GlobalTheory.homotopyInv_quot_iInf_ker_retractions) | (intros; apply GlobalTheory.homotopyInv_quot_iInf_ker_retractions  <;> assumption)
end _root_.GlobalTheory.T
