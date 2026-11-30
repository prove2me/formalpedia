-- Prove2me | solution 1 for PI.GoodTwo.AlgebraicValuationTrichotomy.mkO_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:41:45.431941+00:00
-- url     : https://prove2.me/submissions/1cfc6923-f9e1-4aa9-a235-270306b5c679

import Definitions.hex_59.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_RatIntOfIntegral
import Definitions.hex_14.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_AlgebraMapMkO
import Theorems.hex_f2.hex_dd.Thm_PI_GoodTwo_AlgebraicValuationTrichotomy_algebraMap_mkO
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
theorem _root_.solution {a b c e : ℤ} (h : mkO m a b = mkO m c e) : a = c ∧ b = e := by
  have h' := congrArg (algebraMap (𝓞 (Kq m)) (Kq m)) h
  simp only [algebraMap_mkO] at h'
  obtain ⟨h1, h2⟩ := QuadraticAlgebra.mk.inj h'
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
end PI.GoodTwo.AlgebraicValuationTrichotomy
