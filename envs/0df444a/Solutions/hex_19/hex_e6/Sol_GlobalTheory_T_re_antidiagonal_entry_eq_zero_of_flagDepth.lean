-- Prove2me | solution 1 for GlobalTheory.T.re_antidiagonal_entry_eq_zero_of_flagDepth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:01:27.83813+00:00
-- url     : https://prove2.me/submissions/bb109b39-85df-4017-a24e-14ec34745393

import Mathlib
import Definitions.hex_d0.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ReAntidiagonalEntryEqZeroOfFlagDepth
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_eb.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ReAntidiagonalEntryEqZeroOfFlagDepthStatement
import Theorems.hex_43.hex_ba.Thm_GlobalTheory_SnMass_VolN_re_corner_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k r : ℕ) (x : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (a : Fin r), x ∈ Nset k r → Dep k r (2 * r - 2 * a.val) (x - 1) → (x (eI k r a) (esI k r a)).re = 0 := by
  first | exact @GlobalTheory.SnMass.VolN.re_corner_eq_zero | exact GlobalTheory.SnMass.VolN.re_corner_eq_zero | (intros; apply GlobalTheory.SnMass.VolN.re_corner_eq_zero <;> assumption)
end _root_.GlobalTheory.T
