-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.BetaIndep.Hp_le_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:32:13.182318+00:00
-- url     : https://prove2.me/submissions/79c7c293-6baf-4e88-a31d-7893012a3109

import Mathlib
import Definitions.hex_d8.hex_29.Def_Formalism_PeriodIntegrals_ScalPairs
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_79.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaIndependence_YliftLeOrth
import Theorems.hex_4c.hex_7f.Thm_PI_UnitaryGroupMassFormula_BetaIndep_orth_anti
import Theorems.hex_43.hex_6d.Thm_P2M_PI_UnitaryGroupMassFormula_BetaLUniq_Xsp_le_UUE__257d80014878


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaIndep
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace PI.UnitaryGroupMassFormula.BetaIndep
theorem _root_.solution (Λ : Submodule (𝓞 E) S.V) (hΛ : Submodule.IsLattice E Λ) {T T' : E}
    (F : LFlag S r T) (F' : LFlag S r T') : Hp Λ F F' ≤ orth S (Xsp F') :=
  orth_anti (PI.UnitaryGroupMassFormula.BetaLUniq.Xsp_le_UUE' S Λ hΛ F F')
end PI.UnitaryGroupMassFormula.BetaIndep
