-- Prove2me | solution 1 for GlobalTheory.T.hasFlagDepthAtLeast_of_free_entries_vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:59:37.040251+00:00
-- url     : https://prove2.me/submissions/f4ea5943-9c96-4fde-83eb-5697212db8ac

import Mathlib
import Definitions.hex_dc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasFlagDepthAtLeastOfFreeEntriesVanish
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_27.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasFlagDepthAtLeastOfFreeEntriesVanishStatement
import Theorems.hex_4c.hex_0d.Thm_GlobalTheory_SnMass_VolN_dep_of_free_coords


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
theorem _root_.solution : ∀ (k r : ℕ) (x : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (d : ℕ), x ∈ Nset k r → (∀ β : Bk r, degB r β < d → cM k r β (Matrix.of.symm x) = 0) → Dep k r d (x - 1) := by
  first | exact @GlobalTheory.SnMass.VolN.dep_of_free_coords | exact GlobalTheory.SnMass.VolN.dep_of_free_coords | (intros; apply GlobalTheory.SnMass.VolN.dep_of_free_coords <;> assumption)
end _root_.GlobalTheory.T
