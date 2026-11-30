-- Prove2me | solution 1 for P2M_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_mem_g__12119bc18023
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T20:06:38.816388+00:00
-- url     : https://prove2.me/submissions/ce2417a0-523e-4ab7-b4c5-e69ab7cbeaff

import Mathlib
import Definitions.hex_49.hex_58.Def_Formalism_PeriodIntegrals_BetaLUniq
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_18.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_EqZeroOfNormLtOne
import Definitions.hex_6f.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_FlagVectorMemLocalization

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat IsDedekindDomain
open PI.UnitaryGroupMassFormula.BetaLUniq.EigA
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq PI.UnitaryGroupMassFormula.BetaLUniq.EigB
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {S : HSpace E}
variable (Λ : Submodule (𝓞 E) S.V)
variable {Λ}
namespace PI.UnitaryGroupMassFormula.BetaLUniq.EigB
theorem _root_.solution (g : ℕ) {x : S.V} (hx : x ∈ Ideal.span {(g : 𝓞 E)} • Λ) : ∃ l ∈ Λ, x = (g : 𝓞 E) • l := by
  rw [Submodule.ideal_span_singleton_smul] at hx
  obtain ⟨l, hl, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  exact ⟨l, hl, rfl⟩
end PI.UnitaryGroupMassFormula.BetaLUniq.EigB
