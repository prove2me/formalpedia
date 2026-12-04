-- Prove2me | solution 1 for GlobalTheory.T.harishChandraSeriesCentralIdempotent_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:54:20.91596+00:00
-- url     : https://prove2.me/submissions/2f77c167-8666-48e9-bece-28ea6f8c82fe

import Mathlib
import Definitions.hex_6f.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HarishChandraSeriesCentralIdempotentNeZero
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_ed.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HarishChandraSeriesCentralIdempotentNeZeroStatement
import Theorems.hex_4a.hex_ce.Thm_GlobalTheory_GLm_eSerC_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime] (L : LabelDatum g), Green → ∀ (n : ℕ) (f : (ZMod g)[X]), f.Monic → f.natDegree = n → f.coeff 0 ≠ 0 → eSerC L n f ≠ 0 := by
  first | exact @GlobalTheory.GLm.eSerC_ne_zero | exact GlobalTheory.GLm.eSerC_ne_zero | (intros; apply GlobalTheory.GLm.eSerC_ne_zero <;> assumption)
end _root_.GlobalTheory.T
