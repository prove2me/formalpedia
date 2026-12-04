-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NlZar.locI_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:34:04.860154+00:00
-- url     : https://prove2.me/submissions/92ea2474-a13c-4c4a-a5ab-2a722ca878d9

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_9e.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_ZariskiCocycleRefinement
import Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineSiteZariskiCoveredByAtlas
import Definitions.hex_4e.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InOpenOfThickeningMorphism
import Definitions.hex_51.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechRefinementCohomologyBijective
import Theorems.hex_a1.hex_f4.Thm_GlobalTheory_CompanionTheory_NlZar_locI_fil
import Theorems.hex_e0.hex_6c.Thm_GlobalTheory_CompanionTheory_NlZar_locI_bot
import Theorems.hex_1c.hex_96.Thm_GlobalTheory_CompanionTheory_NlZar_locI_span
import Theorems.hex_87.hex_6a.Thm_GlobalTheory_CompanionTheory_NlZar_locI_sup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NlZar
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {p : ℕ} {X : Scheme.{0}}
    {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I}
variable {Q : ObjectProperty (Thick (nlFun γ p X q κ))} {hl : ∀ (T : Thick (nlFun γ p X q κ)) (a : T.B), Q T → Q (locN T a)}
namespace GlobalTheory.CompanionTheory.NlZar
theorem _root_.solution (r : Option ℤ) (c : R) : LocI hl (stdI Q r c) := by
  cases r
  · exact locI_sup locI_bot (locI_span c)
  · exact locI_sup (locI_fil _) (locI_span c)
end GlobalTheory.CompanionTheory.NlZar
