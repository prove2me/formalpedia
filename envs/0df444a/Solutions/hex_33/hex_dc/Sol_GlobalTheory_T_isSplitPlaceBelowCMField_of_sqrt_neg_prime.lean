-- Prove2me | solution 1 for GlobalTheory.T.isSplitPlaceBelowCMField_of_sqrt_neg_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:31:31.729476+00:00
-- url     : https://prove2.me/submissions/d6337f25-8270-4899-8cce-729c1d13d380

import Mathlib
import Definitions.hex_f4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSplitPlaceBelowCMFieldOfSqrtNegPrime
import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuationComplexConjOfNotSplit
import Definitions.hex_92.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsSquareOneAddFourMul
import Definitions.hex_4a.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSplitPlaceBelowCMFieldOfSqrtNegPrimeStatement
import Theorems.hex_4b.hex_01.Thm_GlobalTheory_SplitOfNegPrime_isSplitAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (p q : ℕ) (δ : L), 0 < p → δ ^ 2 = -(p : L) → ((8 * q : ℕ) : ℤ) ∣ (p : ℤ) + 1 → ∀ w : HeightOneSpectrum (𝓞 L), (q : 𝓞 L) ∈ w.asIdeal → GlobalTheory.UnitaryBC.IsSplitAt w := by
  first | exact @GlobalTheory.SplitOfNegPrime.isSplitAt | exact GlobalTheory.SplitOfNegPrime.isSplitAt | (intros; apply GlobalTheory.SplitOfNegPrime.isSplitAt <;> assumption)
end _root_.GlobalTheory.T
