-- Prove2me | Definitions.hex_59.hex_77.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PrimeRpowNegLevelLe
-- name    : Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PrimeRpowNegLevelLe
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T08:31:25.976541+00:00
-- url     : https://prove2.me/theorems/5977c36b-ea8f-4e24-a040-8d41437979b1
-- title:
--   Prime Rpow Neg Level Le
-- statement:
--   Definitions and structural lemmas for Prime Rpow Neg Level Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/PrimeRpowNegLevelLe.lean

import Definitions.hex_08.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SummableAndTsumLeTwoMulDivOfLeDivPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
namespace Formalism.MainNotions.AuxBlock8.Pf.G5
variable {D : D7} {L : SizeData₂ D}
def c1 (L : SizeData₂ D) (C : ℝ) : ℝ := C * (cG L + L.etaSz) * Real.log (2 * L.sc.a)
def c2 (L : SizeData₂ D) (C : ℝ) : ℝ :=
  C * (rG L.sc : ℝ) * L.sc.b' * Real.log L.sc.x +
    C * Real.log L.sc.x * (L.sc.a * ((((D.R.k : ℝ) * L.sc.x ^ Scale.A) ^ 4)⁻¹))
def c3 (L : SizeData₂ D) (C bo : ℝ) : ℝ :=
  L.sc.b' / L.sc.x + L.etaSz + C * L.sc.w'' D.R.n * Real.log L.sc.x / L.sc.delta1 + bo
def c4 (K : Consts) (L : SizeData₂ D) (C : ℝ) : ℝ :=
  C * Real.log L.sc.x * (La K L.sc * L.sc.a / D.R.k + L.sc.a / L.sc.p0 D.R.k)
def cfl (D : D7) (s : Scale) (C : ℝ) : ℝ :=
  C * (D.R.f : ℝ) * (Nm D ^ 2 * Real.log s.a + Real.log s.a ^ 2 / Real.log 2)
end Formalism.MainNotions.AuxBlock8.Pf.G5
end


