-- Prove2me | solution 1 for GlobalTheory.T.polynomial_roots_of_closed_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:34:40.960452+00:00
-- url     : https://prove2.me/submissions/a8ae4d41-c904-4106-87d5-9e2af616c50b

import Mathlib
import Definitions.hex_2d.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolynomialRootsOfClosedQuotient
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_62.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolynomialRootsOfClosedQuotientStatement
import Theorems.hex_30.hex_7c.Thm_GlobalTheory_CompanionTheory_RootsUpToUnits_roots_of_dich


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {S : Type} [CommRing S] (ϖ : S), ϖ ∈ (⊥ : Ideal S).jacobson → ϖ ∈ nonZeroDivisors S → Dich ϖ → Aic (S ⧸ Ideal.span {ϖ ^ 2}) → Roots ϖ := by
  first | exact @GlobalTheory.CompanionTheory.RootsUpToUnits.roots_of_dich | exact GlobalTheory.CompanionTheory.RootsUpToUnits.roots_of_dich | (intros; apply GlobalTheory.CompanionTheory.RootsUpToUnits.roots_of_dich <;> assumption)
end _root_.GlobalTheory.T
