-- Prove2me | Definitions.hex_90.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExistsTruncatedIntegralChart
-- name    : Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExistsTruncatedIntegralChart
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T04:19:48.877867+00:00
-- url     : https://prove2.me/theorems/90864f7d-1c37-438a-bbdf-1a906bc094ac
-- title:
--   Exists Truncated Integral Chart
-- statement:
--   Definitions and structural lemmas for Exists Truncated Integral Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/ExistsTruncatedIntegralChart.lean

import Definitions.hex_76.hex_d7.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartTransportSt
import Definitions.hex_07.hex_16.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_IntChartSt
import Definitions.hex_28.hex_20.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_SaturationChartsHolds
import Theorems.hex_8d.hex_84.Thm_Formalism_L2_Pj_SaturatedCharts_chartTan_of
import Theorems.hex_a4.hex_fe.Thm_Formalism_L2_Pj_SaturatedCharts_combAt_of_prodPts
import Theorems.hex_2d.hex_03.Thm_Formalism_L2_Pj_SaturatedCharts_fst_comp_jetTan
import Theorems.hex_5a.hex_59.Thm_Formalism_L2_Pj_SaturatedCharts_prodPts_of_combAt
import Theorems.hex_bf.hex_ec.Thm_Formalism_L2_Pj_SaturatedCharts_tanAt_of
import Theorems.hex_24.hex_8b.Thm_P2M_Formalism_L2_Pj_SaturatedCharts_isTan_iff__d04a1e6c1c1d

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open Formalism.L2.Pj.SaturatedCharts (toT prodPts_of_combAt combAt_of_prodPts chartTan_of tanAt_of isTan_iff' fst_comp_jetTan)
attribute [local instance] Over.cartesianMonoidalCategory
section Lemmas
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}}
variable {V : Type} [CommRing V] (t : SAB H (Sp V))
end Lemmas
section Main
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)]
end Main
end Formalism.MainNotions.ModuliIntegralCharts.H1


