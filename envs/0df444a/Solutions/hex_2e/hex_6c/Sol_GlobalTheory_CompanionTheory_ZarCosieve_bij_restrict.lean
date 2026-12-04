-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ZarCosieve.bij_restrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:47:40.720317+00:00
-- url     : https://prove2.me/submissions/2513c5c3-39aa-4c77-91c5-6f7fd9ee08c4

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_9e.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_ZariskiCocycleRefinement
import Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineSiteZariskiCoveredByAtlas
import Definitions.hex_a1.hex_9f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_AdmissibleMap
import Definitions.hex_ed.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CohomologyRestrictionBetweenStableFamilies
import Theorems.hex_7a.hex_d7.Thm_GlobalTheory_CompanionTheory_ZarCosieve_bij_of_upTo
import Theorems.hex_87.hex_a7.Thm_GlobalTheory_CompanionTheory_ZarCosieve_onto
import Theorems.hex_31.hex_4a.Thm_CrystallineSemistableComparison_B_P_zar
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull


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
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Site
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ZarCosieve
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {p : ℕ} {X : Scheme.{0}}
  {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I}
variable {Q' : ObjectProperty (Thick (nlFun γ p X q κ))}
namespace GlobalTheory.CompanionTheory.ZarCosieve
theorem _root_.solution {Q₁ : ObjectProperty (Thick (nlFun γ p X q κ))} (h : Q₁ ≤ Q') (F : Q'.FullSubcategory ⥤ ModuleCat.{0} R)
    (hZ : B.ZarCov F fun T => Q₁ T.obj) (j : ℕ) :
    Function.Bijective ((CH.Mor.restrict F (ObjectProperty.ιOfLE h)).pull j) :=
  bij_of_upTo _ (B.P.zar F _ (ObjectProperty.ιOfLE h) (onto h) hZ j j le_rfl)
end GlobalTheory.CompanionTheory.ZarCosieve
