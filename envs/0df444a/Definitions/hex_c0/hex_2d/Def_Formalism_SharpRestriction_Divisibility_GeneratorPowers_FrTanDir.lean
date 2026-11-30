-- Prove2me | Definitions.hex_c0.hex_2d.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrTanDir
-- name    : Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrTanDir
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T19:46:12.131156+00:00
-- url     : https://prove2.me/theorems/c02dcc40-94b9-5e64-8ccd-cc59d576b0cc
-- title:
--   Fr Tan Dir
-- statement:
--   Definitions and structural lemmas for Fr Tan Dir, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/FrTanDir.lean

import Definitions.hex_21.hex_e6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrTanPf
import Definitions.hex_88.hex_f6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_BoxTuple
import Definitions.hex_2e.hex_e3.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrTanDirAlg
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
namespace Formalism.MainNotions.ModuliIntegralCharts.H1.FrTanDir
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1.FrTan
attribute [local instance] Over.cartesianMonoidalCategory
end Formalism.MainNotions.ModuliIntegralCharts.H1.FrTanDir


