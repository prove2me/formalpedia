-- Prove2me | solution 1 for GlobalTheory.T.topDegreeFormCoeff_prod_blockSymbol_det_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T16:20:37.496063+00:00
-- url     : https://prove2.me/submissions/e1b8c2b6-b74a-4bc6-988f-3beb0f71e754

import Mathlib
import Definitions.hex_32.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffProdBlockSymbolDetPow
import Mathlib
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_ac.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockSymApply
import Definitions.hex_b3.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffProdBlockSymbolDetPowStatement
import Theorems.hex_29.hex_4c.Thm_GlobalTheory_DomainDens_topCoeff_prod_blockSym_det_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] (p q n : ℕ) (h : Fintype.card (ι × Fin p × Fin q) = n) (h1 : Fintype.card (Unit × Fin p × Fin q) = p * q), GlobalTheory.GoodMetric.topCoeff (∏ τ, (GlobalTheory.DomainDens.blockSym h τ).det ^ q) = GlobalTheory.GoodMetric.topCoeff ((GlobalTheory.DomainDens.blockSym h1 ()).det ^ q) ^ Fintype.card ι := by
  first | exact @GlobalTheory.DomainDens.topCoeff_prod_blockSym_det_pow | exact GlobalTheory.DomainDens.topCoeff_prod_blockSym_det_pow | (intros; apply GlobalTheory.DomainDens.topCoeff_prod_blockSym_det_pow <;> assumption)
end _root_.GlobalTheory.T
