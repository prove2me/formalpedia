-- Prove2me | solution 1 for GlobalTheory.T.square_zero_deformation_factors_through_linear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:20:29.961037+00:00
-- url     : https://prove2.me/submissions/aa542ce3-de83-45a6-b5ad-65c2865df831

import Mathlib
import Definitions.hex_16.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareZeroDeformationFactorsThroughLinear
import Mathlib
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareZeroDeformationFactorsThroughLinearStatement
import Theorems.hex_38.hex_88.Thm_GlobalTheory_FirstOrderPoints_exists_linearCombination_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R₀ B K : Type) [CommRing R₀] [CommRing B] [Algebra R₀ B] [Field K] (n : ℕ),
    Algebra.IsStandardSmoothOfRelativeDimension n R₀ B → ∀ (ι : Type) [Fintype ι], Fintype.card ι = n →
    ∀ R : B →+* TrivSqZeroExt K (ι → K), (∀ a : R₀, R (algebraMap R₀ B a) = TrivSqZeroExt.inl (R (algebraMap R₀ B a)).fst) →
    (∀ M M' : ι → K, (TrivSqZeroExt.map (Fintype.linearCombination K M)).toRingHom.comp R =
      (TrivSqZeroExt.map (Fintype.linearCombination K M')).toRingHom.comp R → M = M') →
    ∀ g : B →+* DualNumber K, (∀ b, (g b).fst = (R b).fst) →
    (∀ a : R₀, g (algebraMap R₀ B a) = TrivSqZeroExt.inl (g (algebraMap R₀ B a)).fst) →
    ∃ M : ι → K, g = (TrivSqZeroExt.map (Fintype.linearCombination K M)).toRingHom.comp R := by
  first | exact @GlobalTheory.FirstOrderPoints.exists_linearCombination_eq | exact GlobalTheory.FirstOrderPoints.exists_linearCombination_eq | (intros; apply GlobalTheory.FirstOrderPoints.exists_linearCombination_eq <;> assumption)
end _root_.GlobalTheory.T
