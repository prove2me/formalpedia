-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Pullback.nabPiece_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:59:42.898911+00:00
-- url     : https://prove2.me/submissions/63180f7a-b367-4a3d-94ac-21bf5e1d6acd

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Theorems.hex_f9.hex_34.Thm_GlobalTheory_TorsionForm_Pullback_wedge_add
import Theorems.hex_38.hex_10.Thm_GlobalTheory_TorsionForm_Pullback_nabHol_add
import Theorems.hex_9f.hex_c2.Thm_GlobalTheory_TorsionForm_Pullback_nabAnti_add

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
theorem _root_.solution (i : Fin n) (v w : E) :
    nabPiece τ h s Q i (v + w) = nabPiece τ h s Q i v + nabPiece τ h s Q i w := by
  simp only [nabPiece, nabHol_add, nabAnti_add, wedge_add]; abel
end GlobalTheory.TorsionForm.Pullback
