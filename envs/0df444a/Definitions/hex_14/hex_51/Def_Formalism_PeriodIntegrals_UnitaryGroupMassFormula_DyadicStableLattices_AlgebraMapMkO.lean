-- Prove2me | Definitions.hex_14.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_AlgebraMapMkO
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_AlgebraMapMkO
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T22:44:49.118983+00:00
-- url     : https://prove2.me/theorems/1451430b-cab4-4cc0-b166-508af414ac31
-- title:
--   Algebra Map Mk O
-- statement:
--   Definitions and structural lemmas for Algebra Map Mk O, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DyadicStableLattices/AlgebraMapMkO.lean

import Definitions.hex_59.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_RatIntOfIntegral
import Theorems.hex_53.hex_4e.Thm_PI_GoodTwo_AlgebraicValuationTrichotomy_isIntegral_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.GoodTwo.AlgebraicValuationTrichotomy
open NumberField QuadraticAlgebra
section
variable (m : ℕ) [Fact (∀ r : ℚ, r ^ 2 ≠ -(m : ℚ) + 1 * r)]
def mkO (x y : ℤ) : 𝓞 (Kq m) :=
  ⟨⟨x, y⟩, by rw [mem_integralClosure_iff]; convert isIntegral_mk m x y⟩
end
end PI.GoodTwo.AlgebraicValuationTrichotomy


