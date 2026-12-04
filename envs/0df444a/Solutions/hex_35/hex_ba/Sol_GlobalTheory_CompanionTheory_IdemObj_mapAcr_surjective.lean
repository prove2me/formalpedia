-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IdemObj.mapAcr_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:18:52.08468+00:00
-- url     : https://prove2.me/submissions/e7e2f0f7-4640-4a85-98e0-b43dbb45930c

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_10.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentLocalizationUniversal
import Theorems.hex_16.hex_44.Thm_GlobalTheory_CompanionTheory_IdemObj_acrisZero_surjective_of_surjective
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IdemObj
variable {l : ℕ} [Fact l.Prime]
variable {A B : PAlg l}
namespace GlobalTheory.CompanionTheory.IdemObj
theorem _root_.solution (f : A ⟶ B) (hs : Function.Surjective (Hom.f f)) (n : ℕ) :
    Function.Surjective (mapAcr f n) := fun x => by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨z, rfl⟩ := acrisZero_surjective_of_surjective f hs y
  exact ⟨A.mkAcr n z, rfl⟩
end GlobalTheory.CompanionTheory.IdemObj
