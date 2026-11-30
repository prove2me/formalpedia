-- Prove2me | Definitions.hex_22.hex_56.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartJetSubPf
-- name    : Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartJetSubPf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T08:05:06.165027+00:00
-- url     : https://prove2.me/theorems/22563783-0f79-59b1-8746-828e3bc4c035
-- title:
--   Chart Jet Sub Pf
-- statement:
--   Definitions and structural lemmas for Chart Jet Sub Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/ChartJetSubPf.lean

import Definitions.hex_bc.hex_25.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartJetSubSt
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ModuliIntegralCharts.H1
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
end Formalism.MainNotions.ModuliIntegralCharts.H1


