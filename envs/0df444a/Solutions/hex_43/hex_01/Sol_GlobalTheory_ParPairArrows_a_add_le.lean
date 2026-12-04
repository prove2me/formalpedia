-- Prove2me | solution 1 for GlobalTheory.ParPairArrows.a_add_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:28:06.985541+00:00
-- url     : https://prove2.me/submissions/49a0c9fe-76e9-432c-9d98-96c1c2ea35d5

import Mathlib
import Definitions.hex_98.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRealThetaParameterPairThetaPartnerSignedParameStatement
import Definitions.hex_7c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsColumnArrows
import Theorems.hex_7d.hex_c5.Thm_GlobalTheory_SignedHC_GridData_a_sub_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.ParPairArrows
open GlobalTheory.SignedHC Finset
variable (G : GridData)
namespace GlobalTheory.ParPairArrows
theorem _root_.solution {l l' : ℕ} (h : l + 1 ≤ l') : G.a l' + G.ga ≤ G.a l := by
  have e := G.a_sub_a l l'
  have h' : (l : ℚ) + 1 ≤ l' := by exact_mod_cast h
  have : (0 : ℚ) ≤ ((l' : ℚ) - l - 1) * G.ga := mul_nonneg (by linarith) (by positivity)
  nlinarith
end GlobalTheory.ParPairArrows
