-- Prove2me | solution 1 for GlobalTheory.MomOne.ChordLaw.der_eqn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:23:47.376286+00:00
-- url     : https://prove2.me/submissions/23de096c-ce40-4879-b30e-93e551dd11dd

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
variable {A B : Type} [CommRing A] [CommRing B]
variable {R : Type} [CommRing R] [Algebra R A]
namespace GlobalTheory.MomOne.ChordLaw
theorem _root_.solution {D : Derivation R A A} {W : WeierstrassCurve A} (hD : Const D W) {u w : A}
    (h : eqn W u w = 0) : fu W u w * D w = fw W u w * D u := by
  obtain ⟨h1, h2, h3, h4, h6⟩ := hD
  have := congrArg D h
  simp only [eqn, map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, h1, h2, h3, h4, h6,
    smul_eq_mul, nsmul_eq_mul, map_zero] at this
  simp only [fu, fw]
  push_cast at this
  linear_combination -this
end GlobalTheory.MomOne.ChordLaw
