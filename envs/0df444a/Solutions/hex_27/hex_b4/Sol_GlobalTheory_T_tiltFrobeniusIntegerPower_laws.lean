-- Prove2me | solution 1 for GlobalTheory.T.tiltFrobeniusIntegerPower_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:17:26.770629+00:00
-- url     : https://prove2.me/submissions/b1113485-0b1f-4303-946d-2a28cec53f77

import Mathlib
import Definitions.hex_10.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltFrobeniusIntegerPowerLaws
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_99.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltFrobeniusIntegerPowerLawsStatement
import Theorems.hex_20.hex_2b.Thm_GlobalTheory_PSer_PwLaws_pw_laws


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.Per GlobalTheory.PSer
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime], (∀ (k : ℤ) (x y : Fl l), pw k (x + y) = pw k x + pw k y) ∧ (∀ (k : ℤ) (x y : Fl l), pw k (x * y) = pw k x * pw k y) ∧ (∀ k : ℤ, pw k (0 : Fl l) = 0) ∧ (∀ (a b : ℤ) (x : Fl l), pw (a + b) x = pw a (pw b x)) ∧ (∀ (n : ℕ) (x : Fl l), pw n x = x ^ l ^ n) ∧ (∀ (k : ℤ) (n : ℕ) (x : Fl l), pw k (x ^ n) = pw k x ^ n) ∧ (∀ (k : ℤ) (x : Fl l), ‖sh (pw k x)‖ = ‖sh x‖ ^ ((l : ℝ) ^ k)) := by
  first | exact @GlobalTheory.PSer.PwLaws.pw_laws | exact GlobalTheory.PSer.PwLaws.pw_laws | (intros; apply GlobalTheory.PSer.PwLaws.pw_laws <;> assumption)
end _root_.GlobalTheory.T
