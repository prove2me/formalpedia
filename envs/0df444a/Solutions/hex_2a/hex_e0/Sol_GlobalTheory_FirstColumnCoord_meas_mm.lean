-- Prove2me | solution 1 for GlobalTheory.FirstColumnCoord.meas_mm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:00:29.37317+00:00
-- url     : https://prove2.me/submissions/7f158b5c-9909-448a-a369-9c209f7fea24

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_34.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolEqOfAedisjoint
import Definitions.hex_a3.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingCons
import Definitions.hex_b2.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralPiProdTwo
import Definitions.hex_a6.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoordinatesInverseFirstColumnInfiniteGL
import Theorems.hex_66.hex_a2.Thm_GlobalTheory_FirstColumnCoord_meas_inv
import Theorems.hex_50.hex_24.Thm_GlobalTheory_FirstColumnCoord_meas_mul
import Theorems.hex_4b.hex_32.Thm_GlobalTheory_FirstColumnCoord_measurable_matrix_of_section_entries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.OrbitTerm
noncomputable section
open GlobalTheory GlobalTheory.FirstColumnCoord
variable {k : ℕ}
variable (s : (Fin (k + 1) → ℂ) → Fin (k + 1) → Fin (k + 1) → ℂ)
variable {s} (hs : ∀ x, x ≠ 0 → (Matrix.of (s x)).det = 1 ∧ ∀ a, s x a 0 = x a)
variable {X : Type} [MeasurableSpace X]
namespace GlobalTheory.FirstColumnCoord
theorem _root_.solution (hm : Measurable s) {A : X → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (hA : ∀ a b, Measurable fun p => A p a b) (a b) : Measurable fun p => mm s (A p) a b :=
  meas_mul hA (measurable_matrix_of_section_entries hm (measurable_pi_lambda _ fun a => meas_inv hA a 0)) a b
end GlobalTheory.FirstColumnCoord
