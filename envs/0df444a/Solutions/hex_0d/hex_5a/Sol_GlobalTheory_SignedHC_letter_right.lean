-- Prove2me | solution 1 for GlobalTheory.SignedHC.letter_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:20:16.748814+00:00
-- url     : https://prove2.me/submissions/af11e57e-c8e6-4ccf-a78e-3c6f9e941b4f

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Theorems.hex_96.hex_1d.Thm_GlobalTheory_SignedHC_IsRegular_sign_eq
import Theorems.hex_19.hex_35.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_sign_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
open GlobalTheory GlobalTheory.SignedHC
namespace GlobalTheory.SignedHC
theorem _root_.solution {S T : SPar} (hT : IsRegular T) (h : Disjoint (entries S) (entries T)) {x : ℚ × Bool}
    (hx : x ∈ T) : letter S T x.1 = if x.2 then .circPlus else .circMinus := by
  rw [letter, if_neg (disjoint_right.1 h (fst_mem_entries hx)), hT.sign_eq hx]
end GlobalTheory.SignedHC
