-- Prove2me | solution 1 for P2M_PI_FRS_coefX_smul__d67ce04137a7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T21:12:12.114697+00:00
-- url     : https://prove2.me/submissions/586a34b1-1c0e-4257-b71d-af2ab7c68148

import Mathlib
import Definitions.hex_9c.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_DualExists
import Definitions.hex_38.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_CoefXOfMem
import Theorems.hex_41.hex_dd.Thm_PI_FRS_coefX_of_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.FRS
open NumberField Formalism.BasicNotions Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
namespace PI.FRS
theorem _root_.solution (F : FlagG S r T) (a : E) (x : S.V) (k : Fin r) (hx : x ∈ F.X) :
    F.coefX (a • x) k = a * F.coefX x k := by
  rw [coefX_of_mem F _ (F.X.smul_mem a hx), coefX_of_mem F _ hx]
  have : (⟨a • x, F.X.smul_mem a hx⟩ : Submodule.span E (Set.range F.e)) = a • ⟨x, hx⟩ := rfl
  rw [this, map_smul, Finsupp.smul_apply, smul_eq_mul]
end PI.FRS
