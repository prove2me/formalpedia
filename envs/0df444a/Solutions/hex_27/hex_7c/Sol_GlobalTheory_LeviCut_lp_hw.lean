-- Prove2me | solution 1 for GlobalTheory.LeviCut.lp_hw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T22:56:20.891478+00:00
-- url     : https://prove2.me/submissions/efce6acc-8774-4ce4-9ec0-bab58866c4db

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_2c.hex_89.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_ClosedEqNabla
import Definitions.hex_04.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDual
import Definitions.hex_c9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLeviProjectionDenominatorsOfHypotheses
import Theorems.hex_8c.hex_cc.Thm_GlobalTheory_LeviCut_lpTen_tmul
import Theorems.hex_d4.hex_2e.Thm_GlobalTheory_LeviCut_lpBeta_apply
import Theorems.hex_fa.hex_64.Thm_GlobalTheory_LeviCut_lpT_spec
import Theorems.hex_f1.hex_9d.Thm_GlobalTheory_LeviCut_lpHw_pos
import Theorems.hex_94.hex_08.Thm_Formalism_GradedWeylDivisibility_hwMem
import Theorems.hex_9f.hex_35.Thm_Formalism_GradedWeylDivisibility_lclosedeq_fd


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
namespace GlobalTheory.LeviCut
theorem _root_.solution (hHw : ResHw) (p q : ℕ) (ν : Fin (p + q) → ℕ) (hν : Antitone ν) :
    fockQ (hw ℚ le_rfl ν) (lpT p q ν ⟨hw ℚ le_rfl ν, hwMem ℚ (p + q) (p + q) le_rfl ν hν⟩ :
      dualWeyl ℚ (p + q) (p + q) ν) = fockQ (hw ℚ le_rfl ν) (hw ℚ le_rfl ν) := by
  have h := lpT_spec p q ν ⟨hw ℚ le_rfl ν, hwMem ℚ (p + q) (p + q) le_rfl ν hν⟩
    ⟨hw ℚ le_rfl ν, hwMem ℚ (p + q) (p + q) le_rfl ν hν⟩
  refine h.trans ?_
  rw [lpBeta_apply]
  show lpK p q ν * lpTen p q (resT ℚ p q (hw ℚ le_rfl ν)) (resT ℚ p q (hw ℚ le_rfl ν)) = _
  rw [hHw p q ν hν, lpTen_tmul, lpK]
  have h1 := (lpHw_pos (fun i => ν (Fin.castAdd q i))).ne'
  have h2 := (lpHw_pos (fun j => ν (Fin.natAdd p j))).ne'
  field_simp
end GlobalTheory.LeviCut
