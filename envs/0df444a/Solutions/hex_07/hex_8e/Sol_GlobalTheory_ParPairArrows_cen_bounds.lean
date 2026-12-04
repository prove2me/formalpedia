-- Prove2me | solution 1 for GlobalTheory.ParPairArrows.cen_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:21:59.103512+00:00
-- url     : https://prove2.me/submissions/2773a371-9021-40e5-acc2-70735e55914c

import Mathlib
import Definitions.hex_98.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRealThetaParameterPairThetaPartnerSignedParameStatement
import Definitions.hex_7c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsColumnArrows
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_25.hex_1b.Thm_GlobalTheory_SignedHC_GridData_mid_eq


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
theorem _root_.solution (hN : G.NearMid) {i : ℕ} (hi : i < G.m) :
    G.a (G.m - i) + G.ga / 2 - 1 ≤ (G.cen (G.m - i) : ℚ) ∧ (G.cen (G.m - i) : ℚ) ≤ G.a (G.m - i) + G.ga / 2 + 1 := by
  have h := hN (G.m - i) (mem_Icc.2 ⟨by omega, by omega⟩)
  rw [G.mid_eq (by omega), abs_le] at h
  constructor <;> linarith [h.1, h.2]
end GlobalTheory.ParPairArrows
