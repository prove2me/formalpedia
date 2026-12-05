-- Prove2me | solution 1 for GlobalTheory.Transfer.dLin_id
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:52:43.317223+00:00
-- url     : https://prove2.me/submissions/6a93ca20-e2b9-4c5b-8278-24718b1f2bb7

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_b9.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BoxTupOfColumnsStatement
import Definitions.hex_34.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartDirectionsAreEigenvectors
import Definitions.hex_37.hex_88.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFramesEL
import Definitions.hex_b1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartFormalBiext
import Definitions.hex_c3.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ChartFromPointDatumOfLawsStatement
import Definitions.hex_5f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UniversalStatementStatement
import Definitions.hex_84.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumSupportRename
import Definitions.hex_f0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_CanonGaugeIndependenceHarmonic
import Definitions.hex_e2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RosIdSt
import Definitions.hex_9f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartColumnsToTupleHarmonicValues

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
open GlobalTheory GlobalTheory.Transfer
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.WickVanishing GlobalTheory.JetSer GlobalTheory.PowGerm
variable {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O]
theorem solution : dLin (pt R (n := 1) d 0) = 1 := by
  classical
  ext i j
  simp only [dLin, pt, coeff_X, Matrix.one_apply]
  by_cases h : i = j
  · simp [h]
  · rw [if_neg h, if_neg]
    intro e
    exact h (congrArg Prod.snd (Finsupp.single_left_injective one_ne_zero e)).symm
