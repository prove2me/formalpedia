-- Prove2me | solution 1 for GlobalTheory.MomOne.ChordLaw.subst_psubst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:24:03.927973+00:00
-- url     : https://prove2.me/submissions/c1584adf-77c2-4e8c-8954-1c7fa3d03786

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_22.hex_f3.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_NodalSeriesPeriods
import Definitions.hex_1a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NatCastMulCoeffOfPderivEq
import Definitions.hex_c2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFormalGroupAdd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.ChordLaw
open MvPowerSeries
variable {k : Type} [CommRing k] {σ τ : Type}
namespace GlobalTheory.MomOne.ChordLaw
theorem _root_.solution {a : σ → MvPowerSeries τ k} (ha : HasSubst a) {g : MvPowerSeries σ k}
    (hg : constantCoeff g = 0) (f : PowerSeries k) :
    subst a (PowerSeries.subst g f) = PowerSeries.subst (subst a g) f := by
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero hg
  rw [PowerSeries.subst, subst_comp_subst_apply hs.const ha]
  rfl
end GlobalTheory.MomOne.ChordLaw
