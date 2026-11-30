-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PDFil.coefFil_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:30:02.811974+00:00
-- url     : https://prove2.me/submissions/e4e8916a-33a7-4f2e-9988-53a8a9b49c61

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_8f.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerPolynomialFiltration
import Theorems.hex_79.hex_da.Thm_GlobalTheory_LogCris_fil_anti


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
open CategoryTheory AlgebraicGeometry Polynomial DividedPowers GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PDFil
variable {B : Type} [CommRing B] {J : Ideal B}
namespace GlobalTheory.CompanionTheory.PDFil
theorem _root_.solution (δ : DividedPowers J) (Q : PDPoly B) {a c : ℕ} (h : a ≤ c) {z : Q.P}
    (hz : z ∈ coefFil δ Q c) : z ∈ coefFil δ Q a :=
  fun k ↦ fil_anti δ (by omega) (hz k)
end GlobalTheory.CompanionTheory.PDFil
