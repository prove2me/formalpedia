-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Pullback.isLinearMap_nabPiece
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:21:13.360408+00:00
-- url     : https://prove2.me/submissions/701c8b7b-c21e-463c-afc7-8d0bb1d37036

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Theorems.hex_0e.hex_be.Thm_GlobalTheory_TorsionForm_Pullback_nabPiece_add
import Theorems.hex_50.hex_68.Thm_GlobalTheory_TorsionForm_Pullback_nabPiece_real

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
theorem _root_.solution (i : Fin n) : IsLinearMap ℝ (nabPiece τ h s Q i) :=
  ⟨nabPiece_add τ h s Q i, fun r v => nabPiece_real τ h s Q i v r⟩
end GlobalTheory.TorsionForm.Pullback
