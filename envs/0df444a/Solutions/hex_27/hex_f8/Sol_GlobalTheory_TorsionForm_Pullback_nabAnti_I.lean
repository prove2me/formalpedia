-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Pullback.nabAnti_I
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:24:16.370303+00:00
-- url     : https://prove2.me/submissions/56e4866b-e33a-4b66-857c-bb447dfab7d4

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Theorems.hex_17.hex_32.Thm_GlobalTheory_TorsionForm_Pullback_dbar_smul_I
import Theorems.hex_c8.hex_37.Thm_GlobalTheory_TorsionForm_Pullback_hor_I
import Theorems.hex_95.hex_46.Thm_GlobalTheory_TorsionForm_Pullback_connForm_I_vec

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
theorem _root_.solution (v : E) : nabAnti τ s Q (Complex.I • v) = -Complex.I • nabAnti τ s Q v := by
  simp only [nabAnti, hor_I, dbar_smul_I, connForm_I_vec, smul_add]
end GlobalTheory.TorsionForm.Pullback
