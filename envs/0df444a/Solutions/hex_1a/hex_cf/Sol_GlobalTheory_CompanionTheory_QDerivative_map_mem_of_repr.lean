-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QDerivative.map_mem_of_repr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:26:01.65736+00:00
-- url     : https://prove2.me/submissions/ee939dac-c3ec-498c-8324-c1402307a176

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_ea.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConnectionOnDividedPowerBasis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Polynomial DividedPowers GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QDerivative
variable {B M : Type} [CommRing B] [AddCommGroup M] [Module B M]
namespace GlobalTheory.CompanionTheory.QDerivative
theorem _root_.solution (e : Module.Basis ℕ B M) (P : Submodule B M) (L : M →ₗ[B] M) (z : M)
    (h : ∀ k, L (e.repr z k • e k) ∈ P) : L z ∈ P := by
  have hz := e.linearCombination_repr z
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hz
  rw [← hz, map_sum]
  exact P.sum_mem fun k _ => h k
end GlobalTheory.CompanionTheory.QDerivative
