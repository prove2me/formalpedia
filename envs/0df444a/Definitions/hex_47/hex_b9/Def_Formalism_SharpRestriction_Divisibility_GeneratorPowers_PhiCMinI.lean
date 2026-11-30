-- Prove2me | Definitions.hex_47.hex_b9.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinI
-- name    : Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinI
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T06:47:57.086536+00:00
-- url     : https://prove2.me/theorems/47b941b9-7fac-4a0e-b3d5-3c3e656256e6
-- title:
--   Phi CMin I
-- statement:
--   Definitions and structural lemmas for Phi CMin I, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/PhiCMinI.lean

import Definitions.hex_44.hex_f6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinB
import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ModuliIntegralCharts.H1.PhiCMin
open NumberField Module Formalism.MainNotions.ModuliIntegralCharts ComplexConjugate
open scoped nonZeroDivisors
variable {E : Type} [Field E] [NumberField E] {Y : Type} [AddCommGroup Y] [Module (𝓞 E) Y]
def etil (ν : Y →ₗ[ℤ] ℤ) (a : Y) : E :=
  ∑ k, ((ν (RingOfIntegers.basis E k • a) : ℤ) : E) * ed E k
end Formalism.MainNotions.ModuliIntegralCharts.H1.PhiCMin


