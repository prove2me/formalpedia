-- Prove2me | solution 1 for CompanionTheory.Groth.triAut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:53:42.956169+00:00
-- url     : https://prove2.me/submissions/34fa25db-8016-46b1-9501-3b63f61e5dc8

import Mathlib
import Definitions.hex_f2.hex_fc.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ProdList
import Definitions.hex_cd.hex_35.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_TriSupportedLe
import Theorems.hex_39.hex_26.Thm_CompanionTheory_Groth_ChartWirtingerDerivatives_tri_bij

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open CompanionTheory CompanionTheory.Groth
namespace CompanionTheory.Groth
theorem _root_.solution : TriAut := fun _ w ψ h => ChartWirtingerDerivatives.tri_bij w ψ h
end CompanionTheory.Groth
