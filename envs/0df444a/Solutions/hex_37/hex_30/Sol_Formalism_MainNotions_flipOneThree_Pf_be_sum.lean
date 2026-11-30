-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.be_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:05:35.081894+00:00
-- url     : https://prove2.me/submissions/05c2de5c-3baf-47c4-81d0-845bb69a61b0

import Definitions.hex_a4.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_IsUnitDetOfOneAdd
import Definitions.hex_33.hex_a6.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoLowerBoundOfEdgeCount
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
variable {p n' : ℕ} (R : RS p n') {m : ℕ} (lam0 : Fin n' → Fin (m + 1) → ℤ)
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (F : Vsp R.Kf lam0) {ι : Type*} (s : Finset ι) (c : ι → R.O)
    (G : ι → Module.Dual R.Kf (Vsp R.Kf lam0)) :
    be p 1 lam0 F (∑ l ∈ s, c l • G l) = ∑ l ∈ s, be p 1 lam0 F (G l) * algebraMap R.O R.Kf (c l) := by
  unfold be
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [LinearMap.smul_apply, Algebra.smul_def, mul_comm]
end Formalism.MainNotions.flipOneThree.Pf
