-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Pullback.nabHol_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:41:02.35994+00:00
-- url     : https://prove2.me/submissions/3a98577e-f30b-4633-adf4-7732f53dce4b

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Theorems.hex_03.hex_3a.Thm_GlobalTheory_TorsionForm_Pullback_dz_add_vector
import Theorems.hex_c1.hex_6a.Thm_GlobalTheory_TorsionForm_Pullback_dz_add_vector_scalar
import Theorems.hex_43.hex_75.Thm_GlobalTheory_TorsionForm_Pullback_hor_add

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
theorem _root_.solution (v w : E) : nabHol τ h s Q (v + w) = nabHol τ h s Q v + nabHol τ h s Q w := by
  simp only [nabHol, pointDifference, hor_add, dz_add_vector, dz_add_vector_scalar, add_smul]; abel
end GlobalTheory.TorsionForm.Pullback
