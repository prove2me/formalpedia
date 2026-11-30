-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PDFil.fil_le_coefIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:46:00.856361+00:00
-- url     : https://prove2.me/submissions/15eea5d0-d8f5-4081-b765-47a4a497c9ae

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_8f.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerPolynomialFiltration
import Theorems.hex_23.hex_7c.Thm_GlobalTheory_CompanionTheory_PDFil_coefFil_anti
import Theorems.hex_51.hex_8b.Thm_GlobalTheory_CompanionTheory_PDFil_prod_dpow_mem_coefFil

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
theorem _root_.solution (δ : DividedPowers J) (Q : PDPoly B) (η : DividedPowers (Q.ext J))
    (h : Q.IsStd δ η) (r : ℕ) : GlobalTheory.PDA.fil η r ≤ coefIdeal δ Q r := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨l, hl, hn, rfl⟩
  exact coefFil_anti δ Q hn (prod_dpow_mem_coefFil δ Q η h l hl)
end GlobalTheory.CompanionTheory.PDFil
