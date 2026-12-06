-- Prove2me | solution 1 for GlobalTheory.LeviCut.leviProj_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:22:19.461729+00:00
-- url     : https://prove2.me/submissions/7d88f28c-5cb9-45b5-b1f8-a6c4d32eb163

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_2c.hex_89.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_ClosedEqNabla
import Definitions.hex_04.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDual
import Definitions.hex_c9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLeviProjectionDenominatorsOfHypotheses
import Theorems.hex_a3.hex_91.Thm_GlobalTheory_LeviCut_lp_comm
import Theorems.hex_27.hex_7c.Thm_GlobalTheory_LeviCut_lp_hw
import Theorems.hex_00.hex_6d.Thm_GlobalTheory_LeviCut_lp_lat
import Theorems.hex_7d.hex_be.Thm_GlobalTheory_LeviCut_lp_vanish
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LeviCut
attribute [local instance] Formalism.GradedWeylDivisibility.lclosedeq_fd
theorem solution : ResLat → ResHw → ResDer → LeviProj := by
  intro hLat hHw hDer p q ν hν c₁ c₂ hc₁ hc₂
  exact ⟨lpT p q ν, fun c hc d hd hcd => lp_comm hDer p q ν c d hc hd hcd,
    lp_lat hLat p q ν hν c₁ c₂ hc₁ hc₂, fun μ x hx hlt => lp_vanish hDer p q ν μ x hx hlt, lp_hw hHw p q ν hν⟩
