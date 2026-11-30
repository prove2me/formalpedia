-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Pullback.connForm_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:23:55.330176+00:00
-- url     : https://prove2.me/submissions/93d2e80c-0ca2-4e6d-b7ca-43b2d0794aa6

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Theorems.hex_f9.hex_34.Thm_GlobalTheory_TorsionForm_Pullback_wedge_add
import Theorems.hex_ba.hex_a4.Thm_GlobalTheory_TorsionForm_Pullback_contr_add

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
namespace GlobalTheory.TorsionForm.Pullback
theorem _root_.solution (b v : E) (w w' : Ext (n + n + g)) :
    connForm τ b v (w + w') = connForm τ b v w + connForm τ b v w' := by
  simp only [connForm, contr_add, wedge_add, smul_add, Finset.sum_add_distrib]
end GlobalTheory.TorsionForm.Pullback
