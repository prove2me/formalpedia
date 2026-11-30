-- Prove2me | solution 1 for PI.FRS.hT_Xa_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:35:58.908015+00:00
-- url     : https://prove2.me/submissions/a1caefaf-4cc0-4916-965d-343afc8d64ad

import Mathlib
import Definitions.hex_9c.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_DualExists
import Definitions.hex_8b.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_CNeZeroOfSame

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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.IdCell
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace PI.FRS
theorem _root_.solution (F : FlagG S r T) (v : S.V) (a : ℕ)
    (hv : ∀ j : Fin r, j.val < a → S.hT v (F.e j) = 0) : ∀ y ∈ F.Xa a, S.hT v y = 0 := by
  have h1 : F.Xa a ≤ LinearMap.ker (S.hT v) :=
    Submodule.span_le.2 (by rintro _ ⟨j, hj, rfl⟩; exact hv j hj)
  intro y hy
  exact LinearMap.mem_ker.1 (h1 hy)
end PI.FRS
