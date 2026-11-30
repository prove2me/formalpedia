-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Pullback.nabHol_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:36:24.271885+00:00
-- url     : https://prove2.me/submissions/6f266f7a-9aa2-496d-a5f3-687b765fa514

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Theorems.hex_e4.hex_4a.Thm_GlobalTheory_TorsionForm_Pullback_dz_real_smul
import Theorems.hex_67.hex_f9.Thm_GlobalTheory_TorsionForm_Pullback_dz_real_smul_scalar
import Theorems.hex_ba.hex_00.Thm_GlobalTheory_TorsionForm_Pullback_hor_real

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
variable (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ)
variable (s : Pt E g → Ext (n + n + g)) (Q : Pt E g)
namespace GlobalTheory.TorsionForm.Pullback
theorem _root_.solution (v : E) (r : ℝ) : nabHol τ h s Q (r • v) = r • nabHol τ h s Q v := by
  simp only [nabHol, pointDifference, hor_real, dz_real_smul, dz_real_smul_scalar, smul_add, smul_assoc]
end GlobalTheory.TorsionForm.Pullback
