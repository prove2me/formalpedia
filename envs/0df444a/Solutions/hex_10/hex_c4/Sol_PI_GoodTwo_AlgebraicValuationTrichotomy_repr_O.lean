-- Prove2me | solution 1 for PI.GoodTwo.AlgebraicValuationTrichotomy.repr_O
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:41:58.485971+00:00
-- url     : https://prove2.me/submissions/ff58af2b-30cc-4ab2-9349-388a2ae9db20

import Definitions.hex_59.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_RatIntOfIntegral
import Definitions.hex_14.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_AlgebraMapMkO
import Theorems.hex_f2.hex_dd.Thm_PI_GoodTwo_AlgebraicValuationTrichotomy_algebraMap_mkO
import Theorems.hex_ec.hex_f8.Thm_PI_GoodTwo_AlgebraicValuationTrichotomy_repr_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.GoodTwo.AlgebraicValuationTrichotomy.algebraMap_mkO

set_option autoImplicit false
noncomputable section
open PI PI.GoodTwo PI.GoodTwo.AlgebraicValuationTrichotomy
open NumberField QuadraticAlgebra
variable (m : ℕ) [Fact (∀ r : ℚ, r ^ 2 ≠ -(m : ℚ) + 1 * r)]
namespace PI.GoodTwo.AlgebraicValuationTrichotomy
theorem _root_.solution (d : ℕ) (hd : Squarefree d) (hdm : d + 1 = 4 * m) (α : 𝓞 (Kq m)) :
    ∃ x y : ℤ, α = mkO m x y := by
  obtain ⟨x, y, h⟩ := repr_int m d hd hdm _ (RingOfIntegers.isIntegral_coe α)
  exact ⟨x, y, FaithfulSMul.algebraMap_injective (𝓞 (Kq m)) (Kq m) (by rw [algebraMap_mkO]; exact h)⟩
end PI.GoodTwo.AlgebraicValuationTrichotomy
