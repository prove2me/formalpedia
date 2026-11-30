-- Prove2me | Definitions.hex_7c.hex_f6.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ChartIndepTruncOfExpGauge
-- name    : Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ChartIndepTruncOfExpGauge
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T13:12:52.577736+00:00
-- url     : https://prove2.me/theorems/7cf6af50-c768-5733-b025-f1ce5e4c3da1
-- title:
--   Chart Indep Trunc Of Exp Gauge
-- statement:
--   Definitions and structural lemmas for Chart Indep Trunc Of Exp Gauge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/ChartIndepTruncOfExpGauge.lean

import Mathlib
import Definitions.hex_e5.hex_c9.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpUniqChart
import Definitions.hex_03.hex_45.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ConstantCoeffPolyAdd
import Definitions.hex_8c.hex_94.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpTiePf
import Definitions.hex_5c.hex_5d.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpChartOf
import Definitions.hex_c8.hex_ee.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpActOf
import Definitions.hex_5d.hex_a6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_LinEig
import Definitions.hex_5f.hex_04.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GaugeUniqPf
import Definitions.hex_a2.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_KillAdd
import Definitions.hex_c4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsNabNotIsNablaPin
import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HarmonicFixedCard
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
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
namespace GlobalTheory.ChartIndepExpTest
open NumberField MvPowerSeries ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
section Quad
variable {S : Type} [CommRing S] {d : ℕ}
abbrev sq2 (i j : Fin d) : Fin 1 × Fin d →₀ ℕ := Finsupp.single (0, i) 1 + Finsupp.single (0, j) 1
def quadMat (q : MvPowerSeries (Fin 1 × Fin d) S) : Matrix (Fin d) (Fin d) S :=
  fun i j => if i ≤ j then coeff (sq2 i j) q else 0
end Quad
end GlobalTheory.ChartIndepExpTest


