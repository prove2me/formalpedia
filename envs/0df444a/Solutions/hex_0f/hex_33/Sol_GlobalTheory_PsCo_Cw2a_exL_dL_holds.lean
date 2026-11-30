-- Prove2me | solution 1 for GlobalTheory.PsCo.Cw2a.exL_dL_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:19:48.855001+00:00
-- url     : https://prove2.me/submissions/1b808aec-d65f-41a5-a223-65c82c9dcef4

import Mathlib
import Definitions.hex_d9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TCoefMInMMul
import Definitions.hex_01.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffAllOnesSumAlgEquivMkDerivationStatement
import Definitions.hex_38.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LambdaCoeffCommutesModeDerivation
import Theorems.hex_83.hex_ae.Thm_GlobalTheory_T_coeff_allOnes_sumAlgEquiv_derivation_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc1.A
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Cw2a
namespace GlobalTheory.PsCo.Cw2a
theorem _root_.solution : GlobalTheory.PsCo.Cw2a.T_exL_dL := by
  intro n L ε x b
  have h := GlobalTheory.T.coeff_allOnes_sumAlgEquiv_derivation_eq (σ := EntIdx n) (L := L) (dM ε x) b
  simpa [exL, dL, inL, allOnes] using h
end GlobalTheory.PsCo.Cw2a
