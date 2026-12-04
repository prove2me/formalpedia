-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TestZar.acr_teich_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T03:08:56.12601+00:00
-- url     : https://prove2.me/submissions/f3823f94-038f-4ab1-8b04-bbd57e86da62

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineSiteZariskiCoveredByAtlas
import Definitions.hex_7f.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversalStatement
import Definitions.hex_d4.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentLocalizationUniversalStatement
import Definitions.hex_58.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentRefinementOfUnimodularStatement
import Definitions.hex_7d.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrTeichProd
import Theorems.hex_05.hex_ca.Thm_CrystallineSemistableComparison_PAlg_mapAcr_toAcr
import Theorems.hex_fc.hex_bf.Thm_GroundTheory_PAdicHodge_AInf_map_teichmuller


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
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TestZar
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.TestZar
theorem _root_.solution {A B : PAlg l} (f : A ⟶ B) (n : ℕ) {a : A.A} (h : Hom.f f a = 1) :
    mapAcr f n (A.toAcr n (WittVector.teichmuller l a)) = 1 := by
  rw [mapAcr_toAcr, mapW, WittVector.map_teichmuller, h, map_one, map_one]
end GlobalTheory.CompanionTheory.TestZar
