-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.NBk.cases3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:30:08.725163+00:00
-- url     : https://prove2.me/submissions/13b984eb-76d6-4909-a2fd-280ad13b2c2b

import Definitions.hex_20.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundVDefs
import Definitions.hex_99.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundV

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.DLm
open PI.UnitaryGroupMassFormula.DLm.NBk
variable {k r : ℕ}
namespace PI.UnitaryGroupMassFormula.DLm.NBk
theorem _root_.solution {P : Fin (2 * r + k + 1) → Prop} (h1 : ∀ a, P (eI k r a)) (h2 : ∀ j, P (wI k r j))
    (h3 : ∀ a, P (esI k r a)) (i : Fin (2 * r + k + 1)) : P i := by
  have hi := i.isLt
  rcases Nat.lt_or_ge i.val r with h | h
  · have e : i = eI k r ⟨i.val, h⟩ := Fin.ext rfl
    rw [e]; exact h1 _
  · rcases Nat.lt_or_ge (r + k) i.val with h' | h'
    · have e : i = esI k r ⟨2 * r + k - i.val, by omega⟩ := Fin.ext (by simp only [esI_val, Fin.val_mk]; omega)
      rw [e]; exact h3 _
    · have e : i = wI k r ⟨i.val - r, by omega⟩ := Fin.ext (by simp only [wI_val, Fin.val_mk]; omega)
      rw [e]; exact h2 _
end PI.UnitaryGroupMassFormula.DLm.NBk
