-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.factor_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:37:52.027515+00:00
-- url     : https://prove2.me/submissions/c880fbff-a207-4849-aa8c-5ebaebb3995c

import Mathlib
import Definitions.hex_3f.hex_ff.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_MassConstUniqueOne
import Definitions.hex_f7.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_AbsNormSpanNatCast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
open Formalism.HermitianLattices.Ext.L3
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
theorem _root_.solution (q η x : ℝ) (hq : q ≠ 1) (hq0 : 0 ≤ q) (hη : η = 1 ∨ η = -1) (k v : ℕ) (hk : 1 ≤ k) :
    q ^ ((k - 1) * v) * x / (1 - η * q⁻¹) * (q ^ v * (1 - η * q⁻¹)) = (q ^ v) ^ k * x := by
  have hne : 1 - η * q⁻¹ ≠ 0 := by
    rcases hη with rfl | rfl
    · rw [one_mul, sub_ne_zero]
      intro h
      exact hq (inv_eq_one.mp h.symm)
    · have : 0 ≤ q⁻¹ := inv_nonneg.2 hq0
      have : 0 < 1 - (-1) * q⁻¹ := by linarith
      exact this.ne'
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, div_mul_eq_mul_div, div_eq_iff hne]
  ring
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
