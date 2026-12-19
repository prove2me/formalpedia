-- Prove2me | solution 1 for GlobalTheory.CovTest.homog_swap_exists_of_ar_calc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T13:47:59.661426+00:00
-- url     : https://prove2.me/submissions/1382d6e9-de6e-43ad-9c39-b5425fde8299

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d4.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfSwap2
import Definitions.hex_bf.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapIdentityFromRegularBaseStatement
import Definitions.hex_9b.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomogeneousSwapRegularStatement
import Definitions.hex_ac.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericDegreePullbackFormulaStatement
import Definitions.hex_2e.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomogSwapSymmetric
import Theorems.hex_9e.hex_69.Thm_GlobalTheory_T_exists_homogeneous_swap_regular
import Theorems.hex_8d.hex_d1.Thm_GlobalTheory_T_generic_degree_pullback_formula
import Theorems.hex_27.hex_9f.Thm_GlobalTheory_T_swap_identity_from_regular_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Published GlobalTheory.CovTest
namespace GlobalTheory.CovTest
theorem _root_.solution : ArCalc → RegularAlteration → ∃ G, Homog G ∧ Swap2 G := fun hC hR =>
  let ⟨G, hG, hS⟩ := GlobalTheory.T.exists_homogeneous_swap_regular hC
  ⟨G, hG, GlobalTheory.T.swap_identity_from_regular_base hC hR GlobalTheory.T.generic_degree_pullback_formula G hS⟩
end GlobalTheory.CovTest
