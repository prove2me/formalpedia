-- Prove2me | solution 1 for GlobalTheory.T.divided_power_morphism_compatible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:51:07.065129+00:00
-- url     : https://prove2.me/submissions/590adec9-2c78-432b-aeeb-b892c7b55640

import Mathlib
import Definitions.hex_fa.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerMorphismCompatible
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_ff.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerMorphismCompatibleStatement
import Theorems.hex_ce.hex_18.Thm_GlobalTheory_CompanionTheory_PdMor_isDPMorphism_of_isPd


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
theorem _root_.solution : ∀ {S : Type} [CommRing S] {S' E E' : Type} [CommRing S'] [CommRing E] [CommRing E'] (π : S →+* E) (π' : S' →+* E') (I : Ideal S) (I' : Ideal S') {J : Ideal E} {J' : Ideal E'} (δ : DividedPowers J) (δ' : DividedPowers J') (F₀ : S →+* S') (F : E →+* E'), Function.Surjective π → PdI I → IsPd π I δ → IsPd π' I' δ' → (∀ x ∈ I, F₀ x ∈ I') → (∀ x, F (π x) = π' (F₀ x)) → DividedPowers.IsDPMorphism δ δ' F := by
  first | exact @GlobalTheory.CompanionTheory.PdMor.isDPMorphism_of_isPd | exact GlobalTheory.CompanionTheory.PdMor.isDPMorphism_of_isPd | (intros; apply GlobalTheory.CompanionTheory.PdMor.isDPMorphism_of_isPd <;> assumption)
end _root_.GlobalTheory.T
