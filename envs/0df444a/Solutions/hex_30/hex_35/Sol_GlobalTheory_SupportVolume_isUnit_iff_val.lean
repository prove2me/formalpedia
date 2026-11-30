-- Prove2me | solution 1 for GlobalTheory.SupportVolume.isUnit_iff_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:35:37.097278+00:00
-- url     : https://prove2.me/submissions/e1b63958-968b-426b-8006-80a6b9af8c2c

import Mathlib
import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_bb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableSetPreSingleton
import Definitions.hex_65.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasureParahoricDatumSupport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound
open GlobalTheory GlobalTheory.SupportVolume
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.SupportVolume
theorem _root_.solution (x : 𝒪[k]) : IsUnit x ↔ valuation k (x : k) = 1 :=
  (Valuation.integer.integers (valuation k)).isUnit_iff_valuation_eq_one
end GlobalTheory.SupportVolume
