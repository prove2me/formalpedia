-- Prove2me | Definitions.hex_59.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_RatIntOfIntegral
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_RatIntOfIntegral
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T07:41:22.376362+00:00
-- url     : https://prove2.me/theorems/5981c15c-c9a5-5d85-933d-d1a7327012b5
-- title:
--   Rat Int Of Integral
-- statement:
--   Definitions and structural lemmas for Rat Int Of Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DyadicStableLattices/RatIntOfIntegral.lean

import Mathlib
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
abbrev Kq (m : ℕ) := QuadraticAlgebra ℚ (-(m : ℚ)) 1
section
variable (m : ℕ) [Fact (∀ r : ℚ, r ^ 2 ≠ -(m : ℚ) + 1 * r)]
instance : NumberField (Kq m) := {}
example : Fintype (ClassGroup (𝓞 (Kq m))) := inferInstance
end
end PI.GoodTwo.AlgebraicValuationTrichotomy


