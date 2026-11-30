-- Prove2me | Definitions.hex_29.hex_02.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_KillAddVal
-- name    : Formalism_SharpRestriction_Divisibility_GeneratorPowers_KillAddVal
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:59:32.15042+00:00
-- url     : https://prove2.me/theorems/29020990-add4-582a-85a3-02962e142456
-- title:
--   Kill Add Val
-- statement:
--   Definitions and structural lemmas for Kill Add Val, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/KillAddVal.lean

import Definitions.hex_e2.hex_ee.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndExp
import Definitions.hex_03.hex_45.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ConstantCoeffPolyAdd
import Definitions.hex_9e.hex_0d.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PartialDerivativeExponent
import Definitions.hex_a9.hex_7c.Def_ReciprocityTheory_ReductiveGroups_Models_FiniteGeneration_FiniteGenerationProofs_SolveV
import Definitions.hex_0f.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_KillAddFin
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
namespace Formalism.MainNotions.ModuliIntegralCharts.H1
open MvPowerSeries NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
namespace KAVal
end KAVal
namespace KAVal
variable {S : Type} [CommRing S] {N : ℕ}
def qβ (q : MvPowerSeries (Fin 1 × Fin N) S) (i j : Fin N) : S :=
  if i ≤ j then coeff (Finsupp.single ((0 : Fin 1), i) 1 + Finsupp.single ((0 : Fin 1), j) 1) q else 0
end KAVal
namespace KAVal
variable {S : Type} [CommRing S] [Algebra ℚ S]
end KAVal
end Formalism.MainNotions.ModuliIntegralCharts.H1


