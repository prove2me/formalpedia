-- Prove2me | solution 1 for LevelTowerAlt.aeval_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:45:54.38622+00:00
-- url     : https://prove2.me/submissions/199282d1-2c7d-47b6-b274-07f689d9f7ac

import Mathlib
import Definitions.hex_29.hex_88.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GfForms
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_d0.hex_9a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideRest
import Definitions.hex_4b.hex_a1.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_AevalZeroOfMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo PositivityTheory.HtPt
open GroundTheory.Heights₂.Heights.CoordinateConeArithVar
open LevelTowerAlt
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
namespace LevelTowerAlt
theorem _root_.solution {A B : Type} [CommRing A] [CommRing B] (σ : A →+* B) (z : (Σ k, J k) → A) (g : MRing J) :
    σ (aeval z g) = aeval (fun p => σ (z p)) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p q hp => simp [hp]
end LevelTowerAlt
