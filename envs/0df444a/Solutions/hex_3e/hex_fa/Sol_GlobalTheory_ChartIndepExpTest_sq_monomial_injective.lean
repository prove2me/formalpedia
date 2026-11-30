-- Prove2me | solution 1 for GlobalTheory.ChartIndepExpTest.sq_monomial_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:16:27.045362+00:00
-- url     : https://prove2.me/submissions/04c5f978-ebea-4157-b678-e8cf6fec0ce4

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
import Definitions.hex_7c.hex_f6.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ChartIndepTruncOfExpGauge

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
open GlobalTheory GlobalTheory.ChartIndepExpTest
open NumberField MvPowerSeries ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
variable {S : Type} [CommRing S] {d : ℕ}
namespace GlobalTheory.ChartIndepExpTest
theorem _root_.solution {i j a b : Fin d} (hij : i ≤ j) (hab : a ≤ b) (h : sq2 i j = sq2 a b) : i = a ∧ j = b := by
  rcases (Finsupp.single_add_single_eq_single_add_single one_ne_zero one_ne_zero).1 h with
    ⟨h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨h1, -⟩
  · exact ⟨congrArg Prod.snd h1, congrArg Prod.snd h2⟩
  · have e1 : i = b := congrArg Prod.snd h1
    have e2 : j = a := congrArg Prod.snd h2
    subst e1 e2
    exact ⟨le_antisymm hij hab, le_antisymm hab hij⟩
  · omega
end GlobalTheory.ChartIndepExpTest
