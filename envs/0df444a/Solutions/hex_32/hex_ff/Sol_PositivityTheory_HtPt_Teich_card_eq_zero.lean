-- Prove2me | solution 1 for PositivityTheory.HtPt.Teich.card_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:57:19.425423+00:00
-- url     : https://prove2.me/submissions/d13c36d0-c736-4983-80c6-b5a1d149bf1c

import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_52.hex_9b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_EqOfPowEqSelf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num NumberField
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Teich
namespace PositivityTheory.HtPt.Teich
theorem _root_.solution {O : Type} [CommRing O] [IsLocalRing O] {F : Type} [Field F] [Fintype F]
    (σ : F →+* IsLocalRing.ResidueField O) :
    ((Fintype.card F : ℕ) : IsLocalRing.ResidueField O) = 0 := by
  rw [← map_natCast σ, FiniteField.cast_card_eq_zero, map_zero]
end PositivityTheory.HtPt.Teich
