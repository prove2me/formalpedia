-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.signedLpLinearMap_surjective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:52:23.489115+00:00
-- url     : https://prove2.me/submissions/0f591b2b-4aa6-4991-b42f-58176ce8f2f4

import Definitions.hex_38.hex_92.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryClassification
import Definitions.hex_9f.hex_32.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryEquivariance
import Theorems.hex_e0.hex_14.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_signedLpLinearMap_injective

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {p : ℝ} (hp : 2 < p)
    {Q Qdual : Point d → Point d} (hsym : SignedLpSymmetry p Q Qdual) :
    Function.Surjective (signedLpLinearMap Q Qdual hsym) :=
  LinearMap.surjective_of_injective (signedLpLinearMap_injective hp hsym)
end V7.Stage5AboveTwoLowerS5A2Envelope
